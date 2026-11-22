"""Trusted local Lean process boundary; producer source code is never executed."""
from pathlib import Path
import json,os,re,signal,subprocess,sys,tempfile
from contextlib import contextmanager
from threading import RLock
from time import monotonic, monotonic_ns, sleep
from .errors import require,VerificationError
from .codec import raw_digest

# Host-owned process policy. Bounded stack space accommodates kernel reduction
# of original-byte packets near the declared cap; producers cannot override it.
CHECKER_STACK_KIB = 65536

def compiler_resource_exhausted(diagnostics):
    return any(marker in diagnostics.lower() for marker in [
        'stack overflow detected', 'maximum recursion depth', 'maximum number of heartbeats',
        'out of memory', 'memory allocation failed'])

def require_compiler_success(exit_code, diagnostics, failure_code):
    if exit_code == 0:
        return
    if compiler_resource_exhausted(diagnostics):
        raise VerificationError('RESOURCE_LIMIT',diagnostics[-4000:])
    raise VerificationError(failure_code,diagnostics[-4000:])

def kill_compiler(child):
    try:
        if os.name == 'posix':
            os.killpg(child.pid, signal.SIGKILL)
        else:
            child.kill()
    except ProcessLookupError:
        pass

def run_unmeasured(command, *, cwd=None, environment, timeout):
    with subprocess.Popen(command, cwd=cwd, env=environment, stdin=subprocess.DEVNULL,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                          start_new_session=os.name == 'posix') as child:
        try:
            stdout, stderr = child.communicate(timeout=timeout)
        except BaseException:
            kill_compiler(child)
            child.wait()
            raise
        return subprocess.CompletedProcess(command, child.returncode, stdout, stderr)

class LeanInstallation:
    def __init__(self,compiler,dependency_directory,*,environment_root=None,environment_manifest=None,
                 expected_environment=None,timeout=60,artifact_directory=None,owned_library=None,owned_library_digest=None,
                 owned_library_catalog=None,owned_library_catalog_digest=None,measure_compiler=False):
        from .proof_environment import ProofEnvironment
        require(type(timeout) is int and timeout>0,'LIMITS_INVALID')
        require(type(measure_compiler) is bool and (not measure_compiler or sys.platform in {'darwin','linux'}),
                'LEAN_MEASUREMENT_PLATFORM')
        require((owned_library is None)==(owned_library_digest is None),'OWNED_LIBRARY_APPROVAL','Supply both a host-selected library and its independent digest')
        require((owned_library_catalog is None)==(owned_library_catalog_digest is None) and
                (owned_library is None or owned_library_catalog is None), 'OWNED_LIBRARY_APPROVAL',
                'Select one host-approved library or catalog by path and digest')
        require(environment_root is not None and environment_manifest is not None and expected_environment is not None,'ENVIRONMENT_MANIFEST_REQUIRED','Supply a host-approved environment root, manifest and external manifest digest')
        self._proof_environment=ProofEnvironment(environment_root,environment_manifest,expected_environment)
        self._compiler=Path(compiler).resolve();self._dependencies=Path(dependency_directory).resolve();self.sources=Path(__file__).resolve().parents[2] / 'lean';self.timeout=timeout
        self.proof_environment.require_selection(self.compiler,self.dependencies)
        self.proof_environment.verify()  # Before executing even compiler --version.
        self.artifact_directory=artifact_directory;self._compiled={};self._session_lock=RLock();self._session_depth=0;self._session_scopes=[];self._environment_epoch=0
        self._owned_libraries={}
        self.compiler_measurements=[] if measure_compiler else None
        self._approved_owned_library=(Path(owned_library),owned_library_digest) if owned_library is not None else None
        self._approved_owned_catalog=None
        if owned_library_catalog is not None:
            from .owned_library import read_approved_catalog
            self._approved_owned_catalog=read_approved_catalog(owned_library_catalog,owned_library_catalog_digest)
        self._library_temporary=tempfile.TemporaryDirectory(prefix='geolean-library-')
        self.library_cache=Path(self._library_temporary.name)
        result=run_unmeasured([str(self.compiler),'--version'],environment=self.environment(),timeout=10)
        require(result.returncode==0 and '4.24.0' in result.stdout and '797c613' in result.stdout,'UNSUPPORTED_LEAN_TOOLCHAIN');self.version=result.stdout.strip()
        require(self.version==self.proof_environment.manifest['compiler']['version'],'ENVIRONMENT_COMPILER_VERSION')
        commit=run_unmeasured([str(self.compiler),'--githash'],environment=self.environment(),timeout=10)
        require(commit.returncode==0 and commit.stdout.strip()=='797c613eb9b6d4ec95db23e3e00af9ac6657f24b','UNSUPPORTED_LEAN_TOOLCHAIN')
        self.compiler_digest=raw_digest(self.compiler.read_bytes())
    @property
    def compiler(self):return self._compiler
    @property
    def dependencies(self):return self._dependencies
    @property
    def proof_environment(self):return self._proof_environment
    def proof_command(self,*arguments):
        return [str(self.compiler),'-j','1','--tstack='+str(CHECKER_STACK_KIB),*arguments]

    def run_compiler(self, command, *, cwd, timeout, kind):
        """Run an owned input or method compilation, optionally retaining child measurements."""
        if self.compiler_measurements is None:
            return run_unmeasured(command, cwd=cwd, environment=self.environment(), timeout=timeout), None
        from .proof_environment import file_hash

        source = cwd / command[-1]
        output = cwd / command[-2]
        source_pin = file_hash(source)
        environment = self.environment()
        timeout_ns = int(timeout * 1_000_000_000)
        started = monotonic_ns()
        with tempfile.TemporaryFile(mode='w+', encoding='utf-8') as stdout, \
                tempfile.TemporaryFile(mode='w+', encoding='utf-8') as stderr:
            with subprocess.Popen(command, cwd=cwd, env=environment, stdin=subprocess.DEVNULL,
                                  stdout=stdout, stderr=stderr, start_new_session=True) as child:
                deadline = started + timeout_ns
                pid = 0
                try:
                    while True:
                        pid, status, usage = os.wait4(child.pid, os.WNOHANG)
                        if pid or monotonic_ns() >= deadline:
                            break
                        sleep(0.01)
                finally:
                    if child.returncode is None:
                        if pid == 0:
                            kill_compiler(child)
                            _, status, usage = os.wait4(child.pid, 0)
                        child.returncode = os.waitstatus_to_exitcode(status)
            elapsed = monotonic_ns() - started
            timed_out = pid == 0
            stdout.seek(0)
            stderr.seek(0)
            result = subprocess.CompletedProcess(command, child.returncode, stdout.read(), stderr.read())
        row = {
            'sequence': len(self.compiler_measurements) + 1, 'kind': kind,
            'argv': command, 'cwd': str(cwd.resolve()), 'environment': environment,
            'compiler_sha256': self.compiler_digest, 'environment_sha256': self.proof_environment.identity,
            'source_sha256': source_pin,
            'object_sha256': file_hash(output) if result.returncode == 0 and output.is_file() and not timed_out else None,
            'returncode': result.returncode, 'timed_out': timed_out,
            'timeout_nanoseconds': timeout_ns, 'wall_nanoseconds': elapsed,
            'user_cpu_nanoseconds': round(usage.ru_utime * 1_000_000_000),
            'system_cpu_nanoseconds': round(usage.ru_stime * 1_000_000_000),
            'peak_memory_bytes': usage.ru_maxrss * (1 if sys.platform == 'darwin' else 1024),
            'diagnostics_sha256': raw_digest((result.stdout + result.stderr).encode('utf-8')),
        }
        identity = json.dumps(row, sort_keys=True, separators=(',', ':'), ensure_ascii=True).encode('ascii')
        pin = raw_digest(identity)
        self.compiler_measurements.append({**row, 'execution_sha256': pin})
        if timed_out:
            raise subprocess.TimeoutExpired(command, timeout, output=result.stdout, stderr=result.stderr)
        return result, pin

    def environment(self, *, local_imports=None):
        if local_imports is None:
            local_imports = (self.library_cache,)
        paths = [str(path) for path in local_imports]
        paths.extend(str(p/'.lake/build/lib/lean') for p in sorted(self.dependencies.iterdir())
                     if (p/'.lake/build/lib/lean').is_dir())
        # Do not inherit library/preload/plugin/sysroot overrides from the caller.
        env={k:v for k,v in os.environ.items() if k in ['HOME','TMPDIR','TEMP','TMP','LANG','LC_ALL','LC_CTYPE','TZ']}
        env.update(PATH=os.pathsep.join([str(self.compiler.parent),'/usr/bin','/bin']),LEAN_SYSROOT=str(self.compiler.parent.parent),LEAN_PATH=os.pathsep.join(paths))
        return env
    @contextmanager
    def session(self,budget=None):
        def tick():
            if budget is not None:budget.tick()
        tick()
        seconds=self.timeout if budget is None else min(self.timeout,budget.limits.seconds-(monotonic()-budget.started))
        require(seconds>0 and self._session_lock.acquire(timeout=max(0,seconds)),'TIME_LIMIT','Timed out waiting for the proof environment')
        scope=budget if budget is not None else (self._session_scopes[-1] if self._session_scopes else None)
        outer=not self._session_scopes or scope is not self._session_scopes[-1]
        entered_epoch=self._environment_epoch
        stable_exit=False
        try:
            if outer:
                self.proof_environment.require_selection(self.compiler,self.dependencies)
                self.proof_environment.verify(tick=tick)
            self._session_depth+=1
            self._session_scopes.append(scope)
            try:
                yield self.proof_environment
            finally:
                self._session_depth-=1
                self._session_scopes.pop()
                if outer:
                    self.proof_environment.verify(tick=tick)
                    require(entered_epoch==self._environment_epoch,'ENVIRONMENT_SESSION_ABORTED','A nested environment failure prevents the surrounding scope from committing')
                    stable_exit=True
        except BaseException:
            # An interrupted or changed environment cannot lend cached objects to
            # a later replay, even if its external files are subsequently restored.
            if outer and not stable_exit:
                self._environment_epoch+=1
                self._compiled.clear()
                from .owned_library import clear_libraries
                clear_libraries(self)
                import shutil
                for item in self.library_cache.iterdir():
                    if item.is_dir():shutil.rmtree(item)
                    else:item.unlink()
            raise
        finally:self._session_lock.release()
    def compile(self,module,*,timeout=None):
        with self.session():return self._compile(module,timeout=timeout)
    def _compile(self,module,*,timeout=None):
        require(type(module) is str and re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*(\.[A-Za-z][A-Za-z0-9_]*)*',module) is not None,'LEAN_MODULE_NAME')
        relative = Path(*module.split('.'))
        source = (self.sources / relative).with_suffix('.lean')
        require(source.resolve().is_relative_to(self.sources) and source.is_file(), 'LEAN_SOURCE_MISSING')
        source_digest = raw_digest(source.read_bytes())
        output = (self.library_cache / relative).with_suffix('.olean')
        output.parent.mkdir(parents=True, exist_ok=True)
        object_digest = None

        with tempfile.TemporaryDirectory(prefix='.compile-', dir=output.parent) as staging:
            pending = Path(staging) / output.name
            try:
                run, measurement = self.run_compiler(
                    self.proof_command('-o', str(pending), str(relative.with_suffix('.lean'))),
                    cwd=self.sources, timeout=timeout or self.timeout, kind='method',
                )
            except subprocess.TimeoutExpired as exc:
                raise VerificationError('TIME_LIMIT', 'Lean compilation exceeded budget') from exc
            try:
                observed_digest = raw_digest(source.read_bytes())
            except OSError as exc:
                raise VerificationError('METHOD_SOURCE_CHANGED', str(source)) from exc
            require(observed_digest == source_digest, 'METHOD_SOURCE_CHANGED', str(source))

            diagnostic = run.stdout + run.stderr
            if run.returncode != 0 and compiler_resource_exhausted(diagnostic):
                require_compiler_success(run.returncode, diagnostic, 'LEAN_LIBRARY_REJECTED')
            if run.returncode == 0:
                require(pending.is_file() and not pending.is_symlink(), 'KERNEL_OBJECT_MISSING', module)
                object_digest = raw_digest(pending.read_bytes())
                pending.replace(output)

        return {
            'module': module, 'compiler': self.version, 'source_sha256': source_digest,
            'object_sha256': object_digest, 'accepted': run.returncode == 0,
            'exit_code': run.returncode, 'diagnostics': diagnostic,
            **({'execution_sha256': measurement} if measurement is not None else {}),
        }
