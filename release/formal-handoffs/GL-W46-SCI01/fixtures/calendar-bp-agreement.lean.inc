#eval decide (combinationReplay 4 (calendar := true) = combinationReplay 4)
#eval decide (combinationReplay 4 (calendar := true) (summarize := true) =
  some (.possible [alternateIdentity, alternateIdentity] (-6)))
#eval decide (combinationReplay 4 (calendar := true) (parameter := 1) (showContacts := true) =
  some (.contactGaps [("hiatus", 15), ("continuity", 0)]))
