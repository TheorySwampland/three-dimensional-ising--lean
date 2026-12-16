import UniqueCFT.Field.Similarity
import UniqueCFT.Conformal.Distribution
import UniqueCFT.Field.ReflectionMixed
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory UniqueCFT
#check @similarity_covariant
#check @similarity_covariant_of_os
#check @kernel_motion
#check @kernel_dilate

example (ν : CriticalState) (p : NormalizationTest) (a : ℕ → ℝ)
    (μ : FieldLaw) (Δ : ℝ) (K : CorrelationKernel)
    (h : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K) :
    SimilarityCovariant Δ K :=
  similarity_covariant h hs hK

open Lean in
set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  for mod in env.allImportedModuleNames do
    if mod == `Reference || (mod.toString.splitOn ".").contains "Challenge" then
      throwError "Unexpected reference or challenge import: {mod}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let decls : Array Name := #[
    ``kernel_dilate,
    ``represents_dilated_kernel,
    ``kernel_motion,
    ``similarity_covariant_of_moments,
    ``similarity_covariant_of_os,
    ``similarity_covariant,
    ``integral_ward_derivative,
    ``integral_ward_by_parts,
    ``integral_jointWardVariation,
    ``smearedTimeWardAt_iff_weak,
    ``weakTimeWardAt_iff_pointwise,
    ``smearedTimeWardAt_iff_pointwise,
    ``SmearedTimeWardAt.time_ward_identity,
    ``SmearedTimeWard.time_ward_identity,
    ``smeared_time_ward_iff,
    ``os_datum_of_limit,
    ``real_gram_column_sq_le,
    ``reflected_word_sum_sq_le,
    ``reflected_point_sum_sq_le,
    ``reflected_one_three_sq_le]
  for decl in decls do
    let axs ← collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do throwError "Bad axiom {ax} at {decl}"
    IO.println s!"{decl}: {axs}"
  IO.println s!"Checked {env.allImportedModuleNames.size} imports, {decls.size} theorems."
