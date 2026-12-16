module

public import UniqueCFT.Lattice.Report.Projection.Tower
public import UniqueCFT.Lattice.Report.Lift.SignedBack
public import UniqueCFT.Lattice.Report.Lift.PairRatio
public import UniqueCFT.Lattice.Report.Projection.Value
import Mathlib.Tactic.Ring

/-! At the last scale only one private letter can remain in an
insertion. Subtracting the field average leaves an exact signed
perturbation of the kernel at that letter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Coupling Lift Null
open scoped Classical Topology

variable {A : Type} [Fintype A] {S : Finset Site} {U : Set (Point 2)}
    {F : Probe A} {z : Site}

theorem base_local (K : Kernel A) {R : ℝ} (hL : Local K R) (a : A)
    (hf : Supported U S F) (hs : ∀ i ∈ S, Metric.ball (latticePoint 1 i) R ⊆ U) :
    Measurable[localField U] (base K a S F) := by
  let _ : MeasurableSpace TemperedField := localField U
  unfold base reading
  exact Finset.measurable_sum _ fun _ _ => (recorded hL _ hs).mul (hf.localAt _)

theorem base_single (K : Kernel A) (a : A) (hf : Supported U {z} F) (X : TemperedField) :
    base K a {z} F X = (K (Coupling.shift (latticePoint 1 z) X)).mean
      (fun y => F (fun _ => y) X) := by
  let e : A ≃ (↥({z} : Finset Site) → A) :=
    { toFun := fun y _ => y
      invFun := fun x => x ⟨z,Finset.mem_singleton_self _⟩
      left_inv := fun _ => rfl
      right_inv := by
        intro x
        funext i
        exact congrArg x (Subtype.ext (Finset.mem_singleton.mp i.property).symm) }
  rw [base,reading,← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun y _ => ?_
  have he : Update.fill {z} a (e y) z = y := by simp [Update.fill,e]
  rw [Lift.record,Finset.prod_singleton,he]
  exact congrArg (_ * ·) (hf.reads X _ (fun _ => y) fun _ hj =>
    (Finset.mem_singleton.mp hj).symm ▸ he)

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {i : P.menu.I}
    {μ : FieldLaw} {n : ℕ} {hn : 0 < n} {Δ : ℝ} {K : Kernel P.menu.A}
    (h : Fixed P i μ n hn Δ K) (a : P.menu.A) {G : Probe P.menu.A}

include h in
theorem single_signed
    (hf : Supported (Metric.ball (latticePoint 1 z) (P.menu.radius i)) {z} G) :
    ∃ L : Signed P i, ∀ (x : Site → P.menu.A) (X : TemperedField),
      L.val (x z) (Coupling.shift (latticePoint 1 z) X) =
        (G x X - base K a {z} G X) * (K (Coupling.shift (latticePoint 1 z) X)).mass (x z) := by
  let B := Metric.ball (latticePoint 1 z) (P.menu.radius i)
  let d := latticePoint 1 (-z)
  let H := fun y X => G (fun _ => y) (Coupling.shift d X)
  let t := fun X => (K X).mean fun y => H y X
  obtain ⟨r,_,hr,hL⟩ := h.support
  have hm (y) : Measurable[localField (region P i)] (fun X => (K X).mass y) :=
    (hL y).mono (localField_mono (Metric.ball_subset_ball hr.le)) le_rfl
  have hs : (fun x => x+d) '' B ⊆ region P i := by
    rintro _ ⟨x,hx,rfl⟩
    have he : d = -latticePoint 1 z := by ext; simp [d,latticePoint]
    change dist (x+d) 0 < P.menu.radius i
    rw [he,dist_zero_right,← sub_eq_add_neg,← dist_eq_norm]
    exact hx
  have hh (y) : Measurable[localField (region P i)] (H y) :=
    ((hf.localAt _).comp (measurable_shift_local d B)).mono (localField_mono hs) le_rfl
  have ht : Measurable[localField (region P i)] t := by
    let _ : MeasurableSpace TemperedField := localField (region P i)
    exact Finset.measurable_sum _ fun y _ => (hm y).mul (hh y)
  obtain ⟨C,hC⟩ := hf.bounded
  let L : Signed P i :=
    { val := fun y X => (H y X - t X) * (K X).mass y
      localAt := fun y => ((hh y).sub ht).mul (hm y)
      bounded := by
        refine ⟨C+C,fun y X => ?_⟩
        rw [abs_mul,abs_of_pos ((K X).positive y)]
        exact (mul_le_of_le_one_right (abs_nonneg _) ((K X).le_one y)).trans
          ((abs_sub _ _).trans (add_le_add (hC _ _) ((K X).abs_mean_bound
            (f := fun b => H b X) (fun _ => hC _ _))))
      zero := by
        intro X
        simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,(K X).total,mul_one]
        rw [sub_eq_zero]
        exact Finset.sum_congr rfl fun y _ => mul_comm _ _ }
  refine ⟨L,fun x X => ?_⟩
  have he : Coupling.shift d (Coupling.shift (latticePoint 1 z) X) = X := by
    rw [show d = latticePoint 1 (-z) from rfl,← shift_sum,add_neg_cancel,
      show latticePoint 1 0 = 0 by ext; simp [latticePoint],shift_zero]
  have hx : G (fun _ => x z) X = G x X :=
    hf.reads X _ x fun j hj => congrArg x (Finset.mem_singleton.mp hj).symm
  rw [base_single K a hf]
  simp only [L,H,t,he,hx]

end UniqueCFT.Report.Projection
end
