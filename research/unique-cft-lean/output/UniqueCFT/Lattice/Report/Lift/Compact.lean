module

public import UniqueCFT.Lattice.Report.Lift.Paired
public import UniqueCFT.Lattice.Report.Projection.Mean
import UniqueCFT.Lattice.Report.Reweight
import Mathlib.Tactic.Linarith

/-! Continuous local kernels are read exactly on every sufficiently
fine mesh in the chosen slot. Their translates and their products
are continuous tests even if their indexing windows overlap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open MeasureTheory Filter QFTModel.Ising3D
open scoped Topology Classical BoundedContinuousFunction

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {i : P.menu.I} {s : ℕ → ℕ} {μ : FieldLaw} {K H : Kernel P.menu.A}
    {W V : ∀ j, Allowed P (s j)} {A : Type} [Fintype A]

theorem Width.test (h : Width ν p μ s) {f : TemperedField → ℝ} {B : ℝ}
    (hf : Continuous f) (hb : ∀ X, |f X| ≤ B) :
    Tendsto (fun j => ∫ σ, f (lattice ν p (s j) σ) ∂ν.val.toMeasure) atTop
      (𝓝 (∫ X, f X ∂μ.toMeasure)) :=
  tendsto_integral_joint (F := fun X (_ : Unit) => f X) h.field
    (tendsto_const_nhds (x := ())) (hf.comp continuous_fst) (fun X _ => hb X)

theorem sensor_distance (F G : Sensor A) :
    Continuous (fun X => (F.read X).distance (G.read X)) :=
  continuous_finsetSum _ fun b _ => ((F.continuous b).sub (G.continuous b)).abs

theorem distance_bound (p q : Law A) : |p.distance q| ≤ 2 := by
  rw [Law.distance,abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  apply (Finset.sum_le_sum fun i _ => abs_sub (p.mass i) (q.mass i)).trans
  simp only [fun i => abs_of_pos (p.positive i), fun i => abs_of_pos (q.positive i),
    Finset.sum_add_distrib,p.total,q.total]
  norm_num

theorem Width.realize (h : Width ν p μ s) (hi : ∀ᶠ j in atTop, P.applicable (s j) i)
    {F : Sensor P.menu.A} (hs : Local F.read (P.menu.radius i))
    (hl : Floor F.read (P.menu.floor/2)) (hf : Parity F.read P.menu.flip)
    (hd : (∫ X, (F.read X).distance ((P.menu.rule i).sensor.read X) ∂μ.toMeasure) <
      P.menu.slack) :
    ∀ᶠ j in atTop, ∃ Y : Allowed P (s j), Y.slot = i ∧ Matches Y F.read := by
  let G := (P.menu.rule i).sensor
  have ht := h.test (sensor_distance F G) (fun _ => distance_bound _ _)
  filter_upwards [hi,ht.eventually_le_const hd] with j hj hh
  have hu := hs.supported (P.radius_pos i) ν p (inv_pos.mpr (Nat.cast_pos.mpr (h.pos j)))
  let Y : Allowed P (s j) :=
    { slot := i
      applies := hj
      table := F.rule ν p (s j:ℝ)⁻¹ (P.domain (s j) i)
      lower := fun _ _ => hl _ _
      flip := fun x b => by
        rw [Sensor.rule_reverse hu]
        exact hf _ _
      near := by
        rw [micro_mean]
        refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun σ => ?_))) hh
        exact (congrArg₂ Law.distance (G.rule_eq ν p hj.2.2.1.1 σ) (F.rule_eq ν p hu σ)).trans
          (Law.distance_symm _ _) }
  refine ⟨Y,rfl,fun σ => ?_⟩
  simpa only [Y,Allowed.copies,Instrument.copies,Instrument.move,Instrument.onPattern,
    smul_zero,add_zero] using F.rule_eq ν p hu σ

theorem sensor_record (F : Sensor A) (S : Finset Site) (x : Site → A) :
    Continuous (record F.read S x) :=
  continuous_finsetProd _ fun i _ =>
    (F.continuous (x i)).comp (Coupling.shift (latticePoint 1 i)).continuous

theorem record_bound (K : Kernel A) (S : Finset Site) (x : Site → A) (X : TemperedField) :
    |record K S x X| ≤ 1 := by
  rw [abs_of_pos (Projection.positive K S x X)]
  exact Projection.record_le K S x X

theorem paired_bound (K H : Kernel A) (S T : Finset Site) (x y : Site → A)
    (F : TemperedField →ᵇ ℝ) (X : TemperedField) :
    |F X * record K S x X * record H T y X| ≤ ‖F‖ := by
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_right (by positivity) (record_bound _ _ _ _)).trans
    ((mul_le_of_le_one_right (by positivity) (record_bound _ _ _ _)).trans
      ((Real.norm_eq_abs _).symm.trans_le (F.norm_coe_le_norm _)))

theorem Width.paired_continuous (h : Width ν p μ s) {F G : Sensor P.menu.A}
    (hw : ∀ j, Matches (W j) F.read) (hv : ∀ j, Matches (V j) G.read) :
    Paired s W V μ F.read G.read := by
  intro S T x y g
  refine (h.test ((g.continuous.mul (sensor_record F S x)).mul (sensor_record G T y))
    (paired_bound F.read G.read S T x y g)).congr' ?_
  filter_upwards with j
  apply integral_congr_ae
  exact .of_forall fun σ => by simp only [Pi.mul_apply,(hw j).record,(hv j).record,lattice]

end UniqueCFT.Report.Lift
end
