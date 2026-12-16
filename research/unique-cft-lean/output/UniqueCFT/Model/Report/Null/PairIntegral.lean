module

public import UniqueCFT.Model.Report.Null.PairOuter
public import UniqueCFT.Model.Report.Profile.OuterBound
public import UniqueCFT.Analysis.Rigidity.Profile.Remove
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Positivity

/-! The integrated physical exterior at energy three restricts
exactly to the regulated scalar Ward kernel. Integrability holds
for every real coordinate and for the whole coefficient ring. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.LevelFamily

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Spatial
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (scalarLevel)
open Profile
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    {hμ : IsSubsequentialScalingLimit ν p mesh μ} {hcf : IsConformalField μ Δ}
    {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {b : Base A}
    {q : A ⊗[ℝ] Space P.menu.A}
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn b q (Arc.report b D q))
    (G : MenuAction Cube.action P.menu)
    (hq : Resampling.realPart b q = encoded P μ K w a)
    (hp : Resampling.RegularEnergy w a q) (ho : Odd n)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hg : ∀ g, (Cube.action.relabel G.act g).SymmetricRing w q)

open Rigidity.Profile
open Rigidity.Arc (inducedGroup inducedSpace inducedComplete)
open Rigidity.Ward (extendSlots regulated integrand)

private theorem integrable_coordinates {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : Rigidity.Profile.Vector → E}
    (h : ∀ l : E →ₗ[ℝ] ℝ, Integrable (fun z => l (f z))) : Integrable f := by
  let β := Module.finBasis ℝ E
  have hh (j) (_ : j ∈ Finset.univ) :
      Integrable (fun z => β.coord j (f z) • β j) :=
    (h (β.coord j)).smul_const _
  exact (integrable_finsetSum _ hh).congr (Filter.Eventually.of_forall fun z => β.sum_repr (f z))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A}
    (hℓ : StationaryLaw b w a q (Arc.Posterior.reverse w a q (Arc.report b D q))
      P.menu.flip (G.act Cube.negative) ℓ)

include hq hp ho hspin hg hℓ

variable {χ : Rigidity.Profile.Vector → ℝ} {r ε : ℝ} {x : Config ι}

omit hspin hg in
theorem pair_integrable (l : A →ₗ[ℝ] ℝ) (hχ : Cutoff χ r) (he : 0 < ε)
    (hx : (r+1)*ε < (separation ι).val x) :
    Integrable (fun z => exterior χ x ε z • Rigidity.Profile.kernel n
      (realCoupling F (outerLevel 3)) (realTable F ℓ l (outerLevel 3)) (extend x z)) := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hχ.radius
  have hx₀ : x ∈ (separation ι).region := lt_trans (by positivity) hx
  have ht := Arc.report_matches b D q
  obtain ⟨c,R',M,hc,hM,hb⟩ := outer_bound F hq hp ht ho hℓ l (e := 3)
    le_rfl (isCompact_singleton (x := x)) (Set.singleton_subset_iff.mpr hx₀)
  have H := critical_real F hq hp ht ho hℓ l (outerLevel (ι := ι) 3)
  obtain ⟨_,_,hh⟩ := H.remove hχ hχ hc
  let S := max R' (‖x‖ + r*ε)
  have hS : 0 < S := lt_of_lt_of_le (by positivity : 0 < ‖x‖ + r*ε) (le_max_right _ _)
  exact (hh x ε S M he hS hM (le_max_right _ _) hx.le
    (fun z hz => hb x (Set.mem_singleton _) z ((le_max_left _ _).trans_lt hz))).1

theorem pair_integral (l : A →ₗ[ℝ] ℝ) (hχ : Cutoff χ r) (he : 0 < ε)
    (hx : (r+1)*ε < (separation ι).val x)
    (v : ι → A ⊗[ℝ] ↥(scalarLevel hμ hcf)) (w' : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    let _ := inducedGroup A
    let _ := inducedSpace A
    outerSlot (fun i => scalarFrame hμ hcf A (v i)) 3 (scalarFrame hμ hcf A w')
      (∫ z, exterior χ x ε z • Rigidity.Profile.kernel n
        (realCoupling F (outerLevel 3)) (realTable F ℓ l (outerLevel 3)) (extend x z)) =
      l (regulated χ ε (markedKernel (Option ι) ℓ F.pairSection F.pairTransfer n) w' x v) := by
  let _ := inducedGroup A
  let _ := inducedSpace A
  let _ := inducedComplete A
  let P := outerSlot (fun i => scalarFrame hμ hcf A (v i)) 3 (scalarFrame hμ hcf A w')
  let W := fun (l' : A →ₗ[ℝ] ℝ) z => exterior χ x ε z • Rigidity.Profile.kernel n
    (realCoupling F (outerLevel 3)) (realTable F ℓ l' (outerLevel 3)) (extend x z)
  let f := integrand χ ε (markedKernel (Option ι) ℓ F.pairSection F.pairTransfer n) w' x v
  have hi (l') : Integrable (W l') := F.pair_integrable G hq hp ho hℓ l' hχ he hx
  have hh (l' : A →ₗ[ℝ] ℝ) z : P (W l' z) = l' (f z) := by
    simp only [W,P,f,integrand,map_smul]
    by_cases hz : exterior χ x ε z = 0
    · rw [hz,zero_smul,zero_smul]
    have hz' : extend x z ∈ (separation (Option ι)).region :=
      he.trans_le (hχ.exterior_dist he hx.le hz)
    rw [outerSlot_apply,F.pair_outer G hq hp ho hspin hg hℓ l' _ hz' v w']
  have hf : Integrable f := integrable_coordinates fun l' =>
    (P.integrable_comp (hi l')).congr (Filter.Eventually.of_forall (hh l'))
  change P (∫ z, W l z) = l.toContinuousLinearMap (∫ z, f z)
  rw [← P.integral_comp_comm (hi l),← l.toContinuousLinearMap.integral_comp_comm hf]
  exact integral_congr_ae (Filter.Eventually.of_forall (hh l))

end UniqueCFT.Report.Null.LevelFamily
end
