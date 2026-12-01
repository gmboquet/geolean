import GeoLean.Wildfire.R02.FootprintProjection

/-! The original bytes of SciCert's manufactured same-area displacement control.
These are development inputs. They contain no field observation or forecast. -/

namespace WildfireFootprintFixture

open GeoLean.Wildfire.R02.FootprintProjection

private def limits : GeoLean.Wire.Limits :=
  { bytes := 2097152, depth := 20, nodes := 90000, stringChars := 16384 }

private def original (digest text : String) : Original :=
  ⟨text.toUTF8.data.toList, digest⟩

private def registration : Original :=
  original "sha256:796ce1c7a991520494fc2b938ea96da67e064e71bc3a7283dd1b1704e6268b70"
    "{\"format\":\"scicert-wildfire-r02-footprint-registration/1\",\"issued_at_s\":100,\"limits\":{\"maximum_extra_m2\":\"0/1\",\"maximum_missed_m2\":\"0/1\",\"maximum_unresolved_observation_m2\":\"0/1\",\"minimum_iou\":\"1/2\"},\"originals\":{\"as_of\":\"sha256:63637162732483f2d08fe9fbf0d8611d86d469f72f8427c16880a444aceeca29\",\"grid\":\"sha256:28651d15a29e0d95f52dd03b89d03230a45968159fe83accfeb65f540e1ca2c7\",\"projection\":\"sha256:aebe8c300f608dcf31fdd47665d06459941fcc395cd3176be8a56e2218e39beb\"},\"scope\":{\"frame_id\":\"local\",\"incident_id\":\"manufactured-incident\",\"time_epoch\":\"utc\"},\"target_s\":200}"

private def grid : Original :=
  original "sha256:28651d15a29e0d95f52dd03b89d03230a45968159fe83accfeb65f540e1ca2c7"
    "{\"basis\":\"EQUAL_AREA_METRE\",\"format\":\"scicert-wildfire-r02-area-grid/1\",\"frame_id\":\"local\",\"orientation\":\"ROWS_SOUTH_TO_NORTH_COLUMNS_WEST_TO_EAST\",\"x_edges_m\":[\"0/1\",\"1/1\",\"3/1\",\"4/1\",\"5/1\"],\"y_edges_m\":[\"0/1\",\"1/1\"]}"

private def candidate : Original :=
  original "sha256:1e53500ac582771eebc9e1d5f92af790f021a8efa4cca5a6f4aafdb2c169b505"
    "{\"as_of_sha256\":\"sha256:63637162732483f2d08fe9fbf0d8611d86d469f72f8427c16880a444aceeca29\",\"format\":\"scicert-wildfire-r02-footprint-forecast/1\",\"grid_sha256\":\"sha256:28651d15a29e0d95f52dd03b89d03230a45968159fe83accfeb65f540e1ca2c7\",\"issued_at_s\":100,\"mask\":[[\"inside\",\"outside\",\"outside\",\"inside\"]],\"model_sha256\":\"sha256:a1eefd8126a1bf062aace9115efee71325eef771739e7606431eed0d96e83af8\",\"projection_sha256\":\"sha256:aebe8c300f608dcf31fdd47665d06459941fcc395cd3176be8a56e2218e39beb\",\"registration_sha256\":\"sha256:796ce1c7a991520494fc2b938ea96da67e064e71bc3a7283dd1b1704e6268b70\",\"role\":\"candidate\",\"target_s\":200}"

private def reference : Original :=
  original "sha256:ad2e6523273f80cfaa035e07779d56bb4ea9557426aaf0656294b9bd77b88541"
    "{\"as_of_sha256\":\"sha256:63637162732483f2d08fe9fbf0d8611d86d469f72f8427c16880a444aceeca29\",\"format\":\"scicert-wildfire-r02-footprint-forecast/1\",\"grid_sha256\":\"sha256:28651d15a29e0d95f52dd03b89d03230a45968159fe83accfeb65f540e1ca2c7\",\"issued_at_s\":100,\"mask\":[[\"inside\",\"outside\",\"inside\",\"outside\"]],\"model_sha256\":\"sha256:dc0d0c46dc99140203f2e1cd9f6f96460e7acc542275aed350e86a5cb20a639d\",\"projection_sha256\":\"sha256:aebe8c300f608dcf31fdd47665d06459941fcc395cd3176be8a56e2218e39beb\",\"registration_sha256\":\"sha256:796ce1c7a991520494fc2b938ea96da67e064e71bc3a7283dd1b1704e6268b70\",\"role\":\"reference\",\"target_s\":200}"

private def observation : Original :=
  original "sha256:017e1d09847f76a21235acfd2e4eaec00106eb25e35e1ca95cfeecc34d15d446"
    "{\"available_at_s\":300,\"collected_at_s\":200,\"format\":\"scicert-wildfire-r02-footprint-observation/1\",\"grid_sha256\":\"sha256:28651d15a29e0d95f52dd03b89d03230a45968159fe83accfeb65f540e1ca2c7\",\"mask\":[[\"inside\",\"outside\",\"inside\",\"outside\"]],\"projection_sha256\":\"sha256:aebe8c300f608dcf31fdd47665d06459941fcc395cd3176be8a56e2218e39beb\",\"registration_sha256\":\"sha256:796ce1c7a991520494fc2b938ea96da67e064e71bc3a7283dd1b1704e6268b70\",\"source_sha256\":\"sha256:1e052c1e4d0b644294ee4ead74451f6bbca1da249b9c53a053c838059af88028\",\"target_s\":200}"

private def swappedCandidate : Original :=
  original "sha256:49a4e8757ef995d86e08596c61b35a1120bb6584a8ce838e2cdf9354616e6849"
    "{\"as_of_sha256\":\"sha256:63637162732483f2d08fe9fbf0d8611d86d469f72f8427c16880a444aceeca29\",\"format\":\"scicert-wildfire-r02-footprint-forecast/1\",\"grid_sha256\":\"sha256:28651d15a29e0d95f52dd03b89d03230a45968159fe83accfeb65f540e1ca2c7\",\"issued_at_s\":100,\"mask\":[[\"inside\",\"outside\",\"outside\",\"inside\"]],\"model_sha256\":\"sha256:a1eefd8126a1bf062aace9115efee71325eef771739e7606431eed0d96e83af8\",\"projection_sha256\":\"sha256:aebe8c300f608dcf31fdd47665d06459941fcc395cd3176be8a56e2218e39beb\",\"registration_sha256\":\"sha256:796ce1c7a991520494fc2b938ea96da67e064e71bc3a7283dd1b1704e6268b70\",\"role\":\"reference\",\"target_s\":200}"

private def documents : Documents Original := ⟨registration, grid, candidate, reference, observation⟩
private def selected : Documents String :=
  ⟨registration.measuredDigest, grid.measuredDigest, candidate.measuredDigest,
    reference.measuredDigest, observation.measuredDigest⟩

private def result : Option Result :=
  (check selected documents 400 limits).toOption.map (·.result)

theorem exact_displaced_forecast_is_adverse :
    result.map Result.candidate =
      some ⟨⟨1 / 3, 1 / 3, 1, 1, 1, 1, 0⟩,
        .adverse, .adverse, .adverse, .within, .adverse⟩ := by
  decide +kernel

theorem exact_comparator_agrees :
    result.map Result.reference =
      some ⟨⟨1, 1, 0, 0, 0, 0, 0⟩, .within, .within, .within, .within, .within⟩ := by
  decide +kernel

private def failure {pins files} (replay : Except Failure (Checked pins files 400 limits)) :
    Option Failure :=
  match replay with
  | .error reason => some reason
  | .ok _ => none

theorem old_digest_refuses_substituted_candidate :
    failure (check selected {documents with candidate := swappedCandidate} 400 limits) =
      some .originalMismatch := by
  decide +kernel

theorem resealed_reference_role_refused_as_candidate :
    failure (check {selected with candidate := swappedCandidate.measuredDigest}
      {documents with candidate := swappedCandidate} 400 limits) = some .scopeRejected := by
  decide +kernel

#print axioms exact_displaced_forecast_is_adverse
#print axioms exact_comparator_agrees
#print axioms old_digest_refuses_substituted_candidate
#print axioms resealed_reference_role_refused_as_candidate

end WildfireFootprintFixture
