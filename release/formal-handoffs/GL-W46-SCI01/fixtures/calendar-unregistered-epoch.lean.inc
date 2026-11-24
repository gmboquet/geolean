#eval decide (combinationReplay 4 (calendar := true) (changed := .unregisteredEpoch) =
  some (.replayRejected (.control "anchor" (.calibration .unsupportedAxis))))
