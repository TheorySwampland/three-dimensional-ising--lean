import UniqueCFT.Lattice.Strip.Lower.Canonical
import UniqueCFT.Lattice.Strip.Lower.Actual
import UniqueCFT.Entropy.Strip.Lower.Shape
import UniqueCFT.Entropy.Strip.Lower.Wedge
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open UniqueCFT UniqueCFT.Entropy.Sweep

open Lean in
set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  for mod in env.allImportedModuleNames do
    if mod == `Reference || (mod.toString.splitOn ".").contains "Challenge" then
      throwError "Unexpected reference or challenge import: {mod}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let decls : Array Name := #[
    ``StripEntropy.join_lower,
    ``StripEntropy.blocks_lower,
    ``StripEntropy.stripGap_lower,
    ``StripEntropy.scaled_lower,
    ``StripEntropy.lower_of_rectangle,
    ``StripEntropy.width_stability,
    ``StripEntropy.eventually_stripGap_lower,
    ``RowLaw.tendsto,
    ``RectangleLaw.length_limit,
    ``RectangleLaw.depth_limit,
    ``RectangleLaw.diagonal,
    ``RectangleLaw.square,
    ``RectangleLaw.log_four_corner,
    ``RectangleLaw.log_convex,
    ``RectangleLaw.continuousAt,
    ``LogFourCorner.strictAnti,
    ``StripEntropy.eventually_above_score,
    ``StripEntropy.canonicalRate_eq,
    ``StripEntropy.tendsto_canonicalRate,
    ``StripEntropy.canonicalRate_eq_rectangleRate,
    ``StripEntropy.exists_recovery_block,
    ``StripEntropy.eventually_rectangle_lower,
    ``StripEntropy.canonical_diagonal,
    ``StripEntropy.canonical_square,
    ``StripEntropy.convex_reading,
    ``StripEntropy.antitone_reading,
    ``StripEntropy.reading_stability,
    ``tendsto_planeStripPairRate,
    ``tendsto_planeStripPairRate_depth,
    ``exists_planeStripPairRate_error,
    ``planeStrip_canonical,
    ``planeStrip_square,
    ``planeStrip_diagonal]
  for decl in decls do
    let axs ← collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do throwError "Bad axiom {ax} at {decl}"
    IO.println s!"{decl}: {axs}"
  IO.println s!"Checked {env.allImportedModuleNames.size} imports, {decls.size} theorems."
