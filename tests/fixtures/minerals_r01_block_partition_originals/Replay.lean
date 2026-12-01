import GeoLean.Minerals.R01.BlockPartitionOriginals

namespace GeoLean.Minerals.R01.BlockPartitionOriginals.FrozenControl

open GeoLean.Minerals.R01.BlockPartition
set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def original (pin text : String) : Original := ⟨pin, text.toUTF8.data.toList⟩

private def selected : Documents := {
  registration := original "sha256:c59e761ea57e5dc737df009c020a1b6c0c87215e86aa37bf1a88c125c7187983"
    (include_str "registration.json")
  model := original "sha256:eb9cb34ad787e99ca506f86776a15038a5426de67ca43e084b612385214fd0fd"
    (include_str "model.json")
  report := original "sha256:a6389743480f2ff6c9f9cfb83c7429e4f5870483d97c1488fa066a238191f364"
    (include_str "report.json")
}

private def pins (docs : Documents) : List String :=
  [docs.registration.measuredDigest, docs.model.measuredDigest, docs.report.measuredDigest]

private def changed : Documents := { selected with
  report := original "sha256:5b104d23b50e21ef60d1be08e458a5f920af6deddab829a223dc271c8764d6f1"
    (include_str "changed-volume.json") }

private def changedGrade : Documents := { selected with
  report := original "sha256:12b9155f98b896636617b9389e58e7b4d1915020f0d233df551b40b45a7a1555"
    (include_str "changed-grade.json") }

private def measured (docs : Documents) (roots : List String) : Option (List (String × List ℚ)) :=
  (check roots docs {}).map (fun rows =>
    rows.map (fun row => (row.name, row.contributions.map Contribution.volumeM3)))

theorem original_report_matches : measured selected (pins selected) =
    some [("different-facies", [1, 2]), ("first", [1, 2])] := by decide +kernel

theorem old_pin_refuses_changed_report : measured changed (pins selected) = none := by decide +kernel

theorem confirmed_new_pin_still_refuses_invented_volume :
    measured changed (pins changed) = none := by decide +kernel

theorem confirmed_new_pin_still_refuses_invented_weighted_grade :
    measured changedGrade (pins changedGrade) = none := by decide +kernel

#print axioms original_report_matches
#print axioms old_pin_refuses_changed_report
#print axioms confirmed_new_pin_still_refuses_invented_volume
#print axioms confirmed_new_pin_still_refuses_invented_weighted_grade

end GeoLean.Minerals.R01.BlockPartitionOriginals.FrozenControl
