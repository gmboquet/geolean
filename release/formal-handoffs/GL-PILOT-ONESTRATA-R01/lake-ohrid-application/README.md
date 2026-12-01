# Original Lake Ohrid application

Run the byte and role verifier from the GeoLean checkout.

```bash
python3 tools/verify_onestrata_ohrid_application.py --controls
```

The verifier reopens the pinned chart, clock, release and cold-capture
publications by Git revision. It checks the source, compiled-object and audit
identities, rebuilds the projections for the local clock, released measurements
and fitted occurrence tensor, and compares both target roles with the exact
forecast bytes and independent measurement sources. The four refusal controls
exercise a substituted observation operator, chart depth, release source and
occurrence tensor. Pass `--roles` with the output's `roles` map to verify a
separately selected map against those same originals.

The Linux join combines the original chart, date fit, observation and local
custody objects. The finite conditioned proof has its separately measured
Darwin object and its own kernel audit. The local Git clock orders the study's
freeze and releases. The two measurements were public before the study.
Historical checkpoint exposure remains unverified. This packet supports the
scoped R01 binding. The complete registered request, selected native witness and
candidate trust record remain the final admission roles.

To replay the Linux join, recover the exact imported objects from the pinned
archives and copy the join source, runner and hash list to a new stage.

```bash
application=release/formal-handoffs/GL-PILOT-ONESTRATA-R01/lake-ohrid-application
chart=release/formal-handoffs/GL-PILOT-ONESTRATA-R01/lake-ohrid-chart
proof=provenance/onestrata-r01/lake-ohrid/approved-linux
stage=$(mktemp -d)
mkdir -p "$stage/imports"
tar -xf "$chart/approved-linux-object.tar.gz" -C "$stage/imports"
tar -xf "$proof/objects.tar.gz" -C "$stage"
tar -xf "$proof/custody-objects.tar.gz" -C "$stage"
mv "$stage"/Ohrid*.olean "$stage/imports/"
tar -xf "$application/approved-linux-objects.tar.gz" -C "$stage" imports/GeoLean/Proof/OneStrataDecimal.olean
cp "$application"/{OhridApplication.lean,replay-approved-linux.sh,evaluated-imports.sha256} "$stage/"
```

Stage this directory on the approved Linux guest and invoke the runner with
its stage path in a loopback-only network namespace.

```bash
sudo -n unshare --net runuser -u "$(id -un)" -- bash "$stage/replay-approved-linux.sh" "$stage"
```
