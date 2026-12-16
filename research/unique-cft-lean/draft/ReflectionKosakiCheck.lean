import UniqueCFT.Entropy.Kosaki.Transfer
import UniqueCFT.Entropy.Kosaki.Modulus
import UniqueCFT.Entropy.Kosaki.Germ
import UniqueCFT.Entropy.Kosaki.FiberExterior
import UniqueCFT.Entropy.Kosaki.GermComplex
import UniqueCFT.Entropy.Kosaki.GermUnion
import UniqueCFT.Field.Ordered.Total
import UniqueCFT.Entropy.Kosaki.TensorUniform
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open UniqueCFT.Entropy.Kosaki

#print axioms UniqueCFT.Entropy.Kosaki.TensorModel.exists_uniform
#print axioms UniqueCFT.Entropy.Kosaki.trial_info_tendsto
#print axioms UniqueCFT.Entropy.Kosaki.WeakTestLimit.of_twoCopy

open Lean in
run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames do
    if (m.toString.splitOn ".").any (fun s => s == "Reference" || s == "Challenge") then
      throwError "Unexpected reference or challenge module {m}"
    if `UniqueCFT.Lattice |>.isPrefixOf m then
      throwError "Unexpected lattice dependency {m}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for decl in #[``norm_le_of_sylvester, ``exists_supported_solution, ``exists_bounded_optimizer,
      ``relativeEntropy_eq, ``relativeEntropy_le_quarter, ``entropy_sandwich,
      ``matrix_info_sandwich, ``trial_info_tendsto, ``weightedPair_gram, ``tendsto_of_gram,
      ``WeakTestLimit.of_twoCopy, ``jointRecovery_of_density, ``TwoCopy.ofLaw,
      ``InnerTrials.of_twoCopy, ``OuterTrials.of_twoCopy, ``extract_weak_pairing,
      ``VacuumChart.observation, ``CoupledDraw.densityRecovery,
      ``PatternWeights.model, ``PatternWeights.chart, ``spinWeights,
      ``spinWeights_correction_sq, ``spinWeights_ratio_sq, ``LocalizedTests.of_commutant,
      ``CoupledDraw.approximation, ``GramBound.closed_under_limits, ``OuterTrials.of_commutant,
      ``OuterTrialsOn.of_commutant, ``Fiber.actExterior_act, ``Fiber.actExterior_adjoint,
      ``germ_projection_tendsto, ``germ_recovery_of_two_sides, ``germ_recovery_of_band,
      ``germ_locality_of_witnesses, ``stable_record_events, ``GermLimit.invisible,
      ``GermLimit.invisible_prefix, ``GermLimit.exists_invisible_prefix, ``GermLimit.generated,
      ``GermLimit.of_exhaustion, ``germ_reflection_fixed, ``GermSeparation.inf,
      ``GermSeparation.reflected, ``bounded_lpMeas_pullback, ``LocalWitness.of_measurable,
      ``LocalWitness.of_normalized, ``record_projection_eq_of_sample,
      ``GermLimit.record_prod, ``GermLimit.prod, ``productSpace_project,
      ``productSpace_iInf, ``lpMeas_prod_iInf, ``lpMeas_iInf, ``lpMeas_iSup,
      ``measure_le_of_rectangles, ``equivalentPair_of_odds, ``lpMeas_sup_iInf,
      ``UniqueCFT.Coupling.lpMeas_localGerm_union,
      ``complexVector_project, ``GermSeparation.reflected_complex,
      ``GermSeparation.reflected_integral, ``germ_projection_dense,
      ``UniqueCFT.OrderedTest.exists_joint, ``UniqueCFT.OrderedTest.monomial_mem,
      ``UniqueCFT.OrderedTest.local_eq_of_moments, ``UniqueCFT.OrderedTest.total,
      ``UniqueCFT.OrderedTest.closure_span,
      ``Kaplansky.graph_closed, ``Kaplansky.clip_norm, ``Kaplansky.exists_close_clip,
      ``Kaplansky.clip_mem, ``Kaplansky.fixed_in_bicommutant,
      ``Kaplansky.exists_bounded, ``TensorModel.exists_uniform] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax}"
  IO.println s!"Verified {env.allImportedModuleNames.size} imports."
