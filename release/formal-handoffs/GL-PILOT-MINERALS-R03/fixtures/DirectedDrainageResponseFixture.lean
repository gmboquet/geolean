import GeoLean.Minerals.R03.DirectedDrainageResponse

namespace GeoLean.Minerals.R03.DirectedDrainageResponseFixture

open GeoLean.Wire GeoLean.Minerals.R03.DirectedDrainageResponse

def request : Original := ⟨"sha256:bdf260304a83352601e1d80d3c929c9d68ee0fbc823438b948d80d30ce53e170", (include_str "request.json").toUTF8.data.toList⟩
def protocol : Original := ⟨"sha256:758eafe6a136be7e22a16f5af290a24e9806d28079cb4d41e54fee13eaaacdce", (include_str "protocol.json").toUTF8.data.toList⟩
def baseline : Original := ⟨"sha256:b5914bd7fbe0883634ae481212010b9cd970860dceba00d6d17cdf2e774a60ac", (include_str "baseline.json").toUTF8.data.toList⟩
def changed : Original := ⟨"sha256:a6dd9453adb0d080145df04ad873214dac473556b078544df26508b1ce0f4a76", (include_str "changed.json").toUTF8.data.toList⟩
def routeSelection : Original := ⟨"sha256:fb1adffab5203b5558170e7aae7be9e88c331a81f8df6dfcc99dc144687ecee5", (include_str "selection.json").toUTF8.data.toList⟩
def route : Original := ⟨"sha256:ab46ebc11651fb4cfbb3533c8bf92592dfac2436d4270e8f141f780faf054c55", (include_str "route.json").toUTF8.data.toList⟩
def baselineIntake : Original := ⟨"sha256:420d03aa7c2683c9f2229f2ba5764b2ce0f105a5c836781c9770cdac121e7061", (include_str "baseline-intake.json").toUTF8.data.toList⟩
def changedIntake : Original := ⟨"sha256:11f576c62272a77113810c71a7407baf67b43533d460a163a647de0b0b7fe605", (include_str "changed-intake.json").toUTF8.data.toList⟩
def report : Original := ⟨"sha256:5da55dfb1a5b219d3b3228f2c8a9d9ff2753a7cd05ee20204f4f5c0124f56838", (include_str "report.json").toUTF8.data.toList⟩

def documents : Documents :=
  ⟨request, protocol, baseline, changed, routeSelection, route, baselineIntake, changedIntake, report⟩

def targetSelection (material : Documents) : Selected := ⟨material.pins, "test-mine-dewatering", 1⟩

def limits : Limits := {bytes := 32768, depth := 20, nodes := 8192, stringChars := 1024}

inductive Outcome where
  | accepted (window : Band) (dewateringShift : Rat) (receiverAmounts drainage : Band) (sourceStatus : String)
  | rejected (failure : Failure)
  deriving DecidableEq, Repr

def observe (selection : Selected) (material : Documents) : Outcome :=
  match check selection material limits with
  | .ok valid =>
    let r := valid.parsed
    .accepted r.window (r.changed.dewatering - r.baseline.dewatering)
      (r.baseline.received.1, r.changed.received.2) r.report r.sourceStatus
  | .error failure => .rejected failure

#guard observe (targetSelection documents) documents = .accepted (10, 20) 3 (5, 8) (1, 3) "OPEN"
#eval observe (targetSelection documents) documents

end GeoLean.Minerals.R03.DirectedDrainageResponseFixture
