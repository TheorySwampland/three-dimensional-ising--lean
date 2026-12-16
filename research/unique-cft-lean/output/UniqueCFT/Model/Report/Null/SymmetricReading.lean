module

public import UniqueCFT.Model.Report.Null.ReadMotion
public import UniqueCFT.Model.Report.Spatial.Section
public import UniqueCFT.Lattice.Report.Spatial.Relabel
import Mathlib.Tactic.Ring

/-! Symmetric rapidly localized observables give symmetric physical
coordinates. The proof uses finite table averages with moving anchors,
and tests the limiting coordinate against its transformed vector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTInfra.Foundation MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Spatial
open _root_.UniqueCFT.Radial (Ambient Space level coordinate coordinate_inner mem_level_iff
  resolved reading_spec move spin spinLp spinLp_move spinLp_ae neg_preserving mirror
  reflect reflectLp reflectLp_move reflectLp_ae axis symmetricLevel)
open _root_.UniqueCFT.Report.Radial (Step Weight)
open scoped Classical Topology RealInnerProductSpace

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {R Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)

include hμ in
private theorem coordinate_fixed (T : Ambient μ →ₗᵢ[ℝ] Ambient μ)
    (J : Space μ →ₗᵢ[ℝ] Space μ)
    (ht : ∀ t y, T (move hcf.1 t y) = move hcf.1 t (T y))
    (hj : ∀ y, (J y).val = T y.val)
    (x : resolved hcf.1) (hx : T x.val = x.val)
    (y : level hcf.1 d) (hy : y = _root_.UniqueCFT.Radial.reading hcf.1 d x)
    (hl : J y.val ∈ level hcf.1 d) : J y.val = y.val := by
  have hm := (mem_level_iff hμ hcf).mp y.property
  have hn := (mem_level_iff hμ hcf).mp hl
  have hc (r : ℝ) : ⟪coordinate hcf.1 d r x.val,J y.val⟫ =
      ⟪coordinate hcf.1 d r x.val,y.val⟫ := by
    rw [coordinate_inner _ _ _ _ hn,coordinate_inner _ _ _ _ hm,hj,← ht,
      ← T.inner_map_map x.val (move hcf.1 (-Real.log r) y.val),hx]
  have hu := reading_spec hcf.1 d x
  rw [← hy] at hu
  unfold _root_.UniqueCFT.Radial.HasCoordinate at hu
  have he : ⟪y.val,J y.val⟫ = ⟪y.val,y.val⟫ :=
    tendsto_nhds_unique (hu.inner tendsto_const_nhds)
      ((hu.inner tendsto_const_nhds).congr fun r => (hc r).symm)
  symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real,J.norm_map,he,real_inner_self_eq_norm_sq]
  ring

variable {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {good : ℕ → Prop}
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hL : Local K R) (hr : R < 1/2)
    (G : MenuAction Cube.action P.menu) (ho : Odd n)
    (F : ↥(localized P.menu.A))
    (hS : ∀ x, F.val (P.menu.flip ∘ x) = F.val x)
    (hG : ∀ g x, F.val ((Cube.action.relabel G.act g).table x) = F.val x)

include h hS in
private theorem spin_reading_fixed (d : ℝ) :
    spin hμ (radialRead hμ hcf hL hr a d F).val = (radialRead hμ hcf hL hr a d F).val := by
  let r := Relabel.spin P.menu.flip P.menu.involutive
  have hi : r.reading F = F := Subtype.ext (funext hS)
  refine coordinate_fixed hμ hcf (spinLp hμ) (spin hμ) (spinLp_move hμ hcf.1)
    (fun _ => rfl) (read hμ hcf hL hr a F) ?_ _ rfl
    (levelSpin hμ hcf d (radialRead hμ hcf hL hr a d F)).property
  refine (read_relabel hμ hcf hL hr a r Neg.neg (spinLp hμ)
    (neg_preserving hμ) (spinLp_ae hμ) ?_ F).trans (by rw [hi])
  intro x k
  refine .of_forall fun X => Finset.prod_congr rfl fun i _ => ?_
  change (K (Coupling.shift (latticePoint 1 i) (-X))).mass (P.menu.flip (x i)) = _
  rw [map_neg,h.flip]

include hs hk hf ho hG in
private theorem mirror_reading_fixed (d : ℝ) (g : Cube) (z : Point 2)
    (hz : (Cube.action.motion g).rigid = mirror z) :
    reflect hμ z (radialRead hμ hcf hL hr a d F).val =
      (radialRead hμ hcf hL hr a d F).val := by
  let r := Cube.action.relabel G.act g
  have hi : r.reading F = F := Subtype.ext (funext (hG g))
  refine coordinate_fixed hμ hcf (reflectLp hμ z) (reflect hμ z) (reflectLp_move hμ hcf.1 z)
    (fun _ => rfl) (read hμ hcf hL hr a F) ?_ _ rfl
    (levelReflect hμ hcf d z (radialRead hμ hcf hL hr a d F)).property
  refine (read_relabel hμ hcf hL hr a r (mirror z).sample (reflectLp hμ z)
    ((mirror z).preserving hμ) (reflectLp_ae hμ z) ?_ F).trans (by rw [hi])
  rw [← hz]
  exact Cube.action.record_motion hμ G.act g ((G.symmetric g).fixed ho hs hk hf)

include h hs hk hf ho hS hG in
theorem symmetric_reading_level (d : ℝ) :
    radialRead hμ hcf hL hr a d F ∈ symmetricLevel hμ hcf d := by
  refine ⟨spin_reading_fixed hμ hcf h hL hr F hS d,?_,?_⟩
  · exact fun i => mirror_reading_fixed hμ hcf hs hk hf hL hr G ho F hG d
      (Cube.axisReflection i) (axis i) (Cube.axisReflection_rigid i)
  exact fun i j _ => mirror_reading_fixed hμ hcf hs hk hf hL hr G ho F hG d
    (Cube.exchange i j) (axis j - axis i) (Cube.exchange_rigid i j)

include h hs hk hf in
theorem symmetric_reading (_hn : 1 < n)
    (G : MenuAction Cube.action P.menu) (ho : Odd n)
    (F : ↥(localized P.menu.A))
    (hS : ∀ x, F.val (P.menu.flip ∘ x) = F.val x)
    (hG : ∀ g x, F.val ((Cube.action.relabel G.act g).table x) = F.val x) :
    radialRead hμ hcf hL hr a 3 F ∈ symmetricLevel hμ hcf 3 :=
  symmetric_reading_level hμ hcf h hs hk hf hL hr G ho F hS hG 3

end UniqueCFT.Report.Null
end
