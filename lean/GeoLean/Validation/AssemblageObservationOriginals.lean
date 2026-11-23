import GeoLean.Validation.AssemblageHistoryLikelihood
import GeoLean.Validation.RegisteredAllowanceEvidence

/-! Bind the joint assemblage packet to the verifier's measured original
and its ordered evidence roster. Source authentication is a host premise. -/
namespace GeoLean.Validation.AssemblageObservation

open GeoLean.General (SourceIndex)
open GeoLean.General.AssemblageLikelihoodSource
open GeoLean.Wire
open SharedBiasOriginals (Document Decoded)
open RegisteredAllowanceOriginals (originalsBind originalsBind_pairwise)

def evidenceDigests (packet : Packet) : List String :=
  packet.assay.sources ++ [packet.historySource, packet.observation.source, packet.observation.genealogy,
    packet.calibration.plan, packet.calibration.register]

structure OriginalSelection where
  packet : SourceIndex
  evidence : List SourceIndex

structure CheckedOriginalReplay (selection : OriginalSelection) (original : Document)
    (evidence : List Document) (limits : Limits) where
  exact_packet : original.Binds selection.packet
  exact_evidence : originalsBind evidence selection.evidence = true
  separate_packet : selection.packet.digest ∉ selection.evidence.map SourceIndex.digest
  decoded : Decoded decodeValidPacket original limits
  exact_roles : selection.evidence.map SourceIndex.digest = evidenceDigests decoded.val

inductive OriginalReplayFailure
  | packetMismatch
  | evidenceMismatch
  | packetAlias
  | packetRejected
  | roleMismatch
  deriving DecidableEq, Repr

def checkOriginalReplay (selection : OriginalSelection) (original : Document)
    (evidence : List Document) (limits : Limits) :
    Except OriginalReplayFailure (CheckedOriginalReplay selection original evidence limits) := do
  if packetBound : original.Binds selection.packet then
    if evidenceBound : originalsBind evidence selection.evidence = true then
      if separate : selection.packet.digest ∉ selection.evidence.map SourceIndex.digest then
        match parsed : Fields.decodeBytes decodeValidPacket original.contents limits with
        | none => .error .packetRejected
        | some packet =>
          if roles : selection.evidence.map SourceIndex.digest = evidenceDigests packet then
            return ⟨packetBound, evidenceBound, separate, ⟨packet, parsed⟩, roles⟩
          else .error .roleMismatch
      else .error .packetAlias
    else .error .evidenceMismatch
  else .error .packetMismatch

def CheckedOriginalReplay.result {selection original evidence limits}
    (checked : CheckedOriginalReplay selection original evidence limits) : ReplayResult :=
  replayResult checked.decoded.val

theorem CheckedOriginalReplay.evidence_binds {selection original evidence limits}
    (checked : CheckedOriginalReplay selection original evidence limits) :
    List.Forall₂ Document.Binds evidence selection.evidence :=
  originalsBind_pairwise checked.exact_evidence

theorem CheckedOriginalReplay.distinct_roles {selection original evidence limits}
    (checked : CheckedOriginalReplay selection original evidence limits) :
    (selection.packet.digest :: selection.evidence.map SourceIndex.digest).Nodup := by
  rw [List.nodup_cons]
  refine ⟨checked.separate_packet, ?_⟩
  rw [checked.exact_roles]
  exact (decodeBytes_valid checked.decoded.property).1

theorem CheckedOriginalReplay.replay_exact {selection original evidence limits}
    (checked : CheckedOriginalReplay selection original evidence limits) :
    Fields.decodeBytes decodeReplay original.contents limits = some checked.result := by
  have parsed := checked.decoded.property
  unfold Fields.decodeBytes at parsed ⊢
  cases extracted : parseBytes original.contents limits with
  | error _ => simp [extracted] at parsed
  | ok value =>
    simp only [extracted] at parsed ⊢
    simp [decodeReplay, parsed, CheckedOriginalReplay.result]

theorem CheckedOriginalReplay.normalized {selection original evidence limits}
    (checked : CheckedOriginalReplay selection original evidence limits) : NormalizedReplay checked.result :=
  decodeReplay_normalized checked.replay_exact

#print axioms CheckedOriginalReplay.evidence_binds
#print axioms CheckedOriginalReplay.distinct_roles
#print axioms CheckedOriginalReplay.replay_exact
#print axioms CheckedOriginalReplay.normalized

end GeoLean.Validation.AssemblageObservation
