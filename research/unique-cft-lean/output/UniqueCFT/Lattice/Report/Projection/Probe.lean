module

public import UniqueCFT.Lattice.Report.Projection.Fold
public import UniqueCFT.Lattice.Report.Projection.Signed
public import UniqueCFT.Lattice.Report.Lift.Width
import Mathlib.Tactic.FieldSimp

/-! A bounded local insertion may use both the magnetic field and
finitely many private letters. One reverse step gives another such
insertion. Averaging its letters gives the rescaled original reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Coupling Lift Radial Null
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Classical

abbrev Probe (A : Type) := (Site → A) → TemperedField → ℝ

structure Supported {A : Type} (U : Set (Point 2)) (S : Finset Site) (F : Probe A) : Prop where
  localAt : ∀ y, Measurable[localField U] (F y)
  reads : ∀ X, Reads S (fun y => F y X)
  bounded : ∃ B : ℝ, ∀ y X, |F y X| ≤ B

def base {A : Type} [Fintype A] (K : Kernel A) (a : A) (S : Finset Site) (F : Probe A)
    (X : TemperedField) := reading K a S (fun y => F y X) X

theorem fine_local {n : ℕ} (hn : 0 < n) (Δ : ℝ) {U V : Set (Point 2)}
    (hU : ∀ x ∈ U, (n:ℝ)⁻¹ • x ∈ V) :
    @Measurable TemperedField TemperedField (localField V) (localField U) (fine n hn Δ) := by
  let _ : MeasurableSpace TemperedField := localField V
  apply measurable_localField
  intro f hf hV
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let e := (ContinuousLinearEquiv.smulLeft (Units.mk0 (n:ℝ) hp.ne') :
    Point 2 ≃L[ℝ] Point 2).toHomeomorph
  let g := dilateTest n hp f
  have hg : HasCompactSupport ⇑g := hf.comp_homeomorph e
  have hs : tsupport ⇑g ⊆ V := by
    change tsupport (⇑f ∘ ⇑e) ⊆ _
    rw [tsupport_comp_eq_preimage]
    intro x hx
    have hy := hU ((n:ℝ) • x) (hV hx)
    rwa [inv_smul_smul₀ hp.ne'] at hy
  exact measurable_const.mul (measurable_eval hg hs)

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {μ : FieldLaw} {n : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a)
    (u : Space P.menu.A) {Δ : ℝ} {K : Kernel P.menu.A}
    {F : Probe P.menu.A} {S O : Finset Site} {U V : Set (Point 2)}
    (h : Fixed P D.slot μ n D.positive Δ K)

def nextProbe (K : Kernel P.menu.A) (Δ : ℝ) (S : Finset Site) (F : Probe P.menu.A) :
    Probe P.menu.A := fun x X =>
  let X' := fine n D.positive Δ X
  numerator D u K S (fun z => F z X') x X' / Lift.record K (touched D S) x X

theorem nextProbe_reads (K : Kernel P.menu.A) (Δ : ℝ) (S : Finset Site) (F : Probe P.menu.A)
    (X : TemperedField) : Reads (touched D S) (fun x => nextProbe D u K Δ S F x X) := by
  intro x y he
  exact congrArg₂ (· / ·) (numerator_reads D u K S _ _ x y he)
    (Finset.prod_congr rfl fun j hj => congrArg (K _).mass (he j hj))

theorem nextProbe_base (K : Kernel P.menu.A) (Δ : ℝ)
    (hf : ∀ X, Reads S (fun y => F y X)) (X : TemperedField) :
    base K a (touched D S) (nextProbe D u K Δ S F) X = base K a S F (fine n D.positive Δ X) := by
  let Y := fine n D.positive Δ X
  change (∑ z : ↥(touched D S) → P.menu.A,
    Lift.record K _ (Update.fill _ a z) X * nextProbe D u K Δ S F (Update.fill _ a z) X) =
      reading K a S (fun y => F y Y) Y
  rw [← numerator_sum D u K (hf Y) Y]
  exact Finset.sum_congr rfl fun _ _ => mul_div_cancel₀ _ (positive K _ _ _).ne'

theorem nextProbe_local (hs : Supported U S F)
    (hu : ∀ x ∈ U, (n:ℝ)⁻¹ • x ∈ V)
    (hj : ∀ j ∈ joint D S, ∀ x ∈ Metric.ball (latticePoint 1 j) (P.menu.radius D.slot),
      (n:ℝ)⁻¹ • x ∈ V)
    (ht : ∀ k ∈ touched D S, Metric.ball (latticePoint 1 k) (P.menu.radius D.slot) ⊆ V)
    (hL : Local K (P.menu.radius D.slot)) (Δ : ℝ) (x : Site → P.menu.A) :
    Measurable[localField V] (nextProbe D u K Δ S F x) := by
  let _ : MeasurableSpace TemperedField := localField V
  refine Measurable.div ?_ (recorded hL x ht)
  unfold numerator reading
  refine Finset.measurable_sum _ fun z _ => Measurable.mul ?_ (Measurable.mul ?_ measurable_const)
  · let W := {z : Point 2 | (n:ℝ)⁻¹ • z ∈ V}
    exact (recorded hL _ (V := W) hj).comp (fine_local D.positive Δ (fun _ hz => hz))
  exact (hs.localAt _).comp (fine_local D.positive Δ hu)

include h in
theorem nextProbe_supported (hs : Supported U S F)
    (hu : ∀ x ∈ U, (n:ℝ)⁻¹ • x ∈ V)
    (hj : ∀ j ∈ joint D S, ∀ x ∈ Metric.ball (latticePoint 1 j) (P.menu.radius D.slot),
      (n:ℝ)⁻¹ • x ∈ V)
    (ht : ∀ k ∈ touched D S, Metric.ball (latticePoint 1 k) (P.menu.radius D.slot) ⊆ V) :
    Supported V (touched D S) (nextProbe D u K Δ S F) := by
  obtain ⟨r,_,hr,hL⟩ := h.support
  have hL' : Local K (P.menu.radius D.slot) :=
    fun y => (hL y).mono (localField_mono (Metric.ball_subset_ball hr.le)) le_rfl
  refine ⟨nextProbe_local D u hs hu hj ht hL' Δ,nextProbe_reads D u K Δ S F,?_⟩
  obtain ⟨B,hB⟩ := hs.bounded
  refine ⟨B / P.menu.floor^(touched D S).card,fun x X => ?_⟩
  have hp : P.menu.floor^(touched D S).card ≤ Lift.record K (touched D S) x X := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => P.menu.pos.le) (fun _ _ => h.lower _ _)
  dsimp only [nextProbe]
  rw [abs_div,abs_of_pos (positive K _ _ _)]
  refine (div_le_div_of_nonneg_right (numerator_bound D u K (fun z => hB z _) S x _)
    (positive _ _ _ _).le).trans ?_
  exact div_le_div_of_nonneg_left ((abs_nonneg _).trans (hB x X)) (pow_pos P.menu.pos _) hp

end UniqueCFT.Report.Projection
end
