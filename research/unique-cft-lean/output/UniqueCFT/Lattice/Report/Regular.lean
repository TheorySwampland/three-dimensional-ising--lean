module

public import UniqueCFT.Lattice.Report.SensorWindow
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

/-! Finite analytic report recipes. Regularity refers to every input
vector, including those outside the support of the limiting field.
The compact windows fit strictly into the chosen physical cube. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D
open scoped NNReal Classical

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A global Lipschitz constant and ordinary real analyticity at every point. -/
def RegularScalar (f : E → ℝ) : Prop :=
  (∃ C : ℝ≥0, LipschitzWith C f) ∧ ∀ z, AnalyticAt ℝ f z

namespace RegularScalar

variable {f g : E → ℝ}

theorem continuous (h : RegularScalar f) : Continuous f := h.1.choose_spec.continuous

theorem const (c : ℝ) : RegularScalar (fun _ : E => c) :=
  ⟨⟨0, LipschitzWith.of_dist_le_mul fun _ _ => by simp⟩, fun _ => analyticAt_const⟩

theorem add (hf : RegularScalar f) (hg : RegularScalar g) :
    RegularScalar (fun z => f z + g z) :=
  ⟨⟨_, hf.1.choose_spec.add hg.1.choose_spec⟩, fun z => (hf.2 z).add (hg.2 z)⟩

theorem sub (hf : RegularScalar f) (hg : RegularScalar g) :
    RegularScalar (fun z => f z - g z) :=
  ⟨⟨_, hf.1.choose_spec.sub hg.1.choose_spec⟩, fun z => (hf.2 z).sub (hg.2 z)⟩

theorem const_mul (hf : RegularScalar f) (c : ℝ) : RegularScalar (fun z => c * f z) := by
  obtain ⟨⟨L, hL⟩, ha⟩ := hf
  refine ⟨⟨‖c‖₊ * L, LipschitzWith.of_dist_le_mul fun x y => ?_⟩,
    fun z => (analyticAt_const (v := c)).mul (ha z)⟩
  rw [Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs,
    mul_assoc, ← Real.dist_eq]
  exact mul_le_mul_of_nonneg_left (hL.dist_le_mul x y) (abs_nonneg _)

theorem mul_const (hf : RegularScalar f) (c : ℝ) : RegularScalar (fun z => f z * c) := by
  simpa only [mul_comm c] using hf.const_mul c

theorem comp (hf : RegularScalar f) (L : H →L[ℝ] E) : RegularScalar (fun z => f (L z)) :=
  ⟨⟨_, hf.1.choose_spec.comp L.lipschitzWith⟩, fun z => (hf.2 _).fun_comp (L.analyticAt z)⟩

theorem sum {ι : Type*} (I : Finset ι) (u : ι → E → ℝ) (h : ∀ i, RegularScalar (u i)) :
    RegularScalar (fun z => ∑ i ∈ I, u i z) := by
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (E := E) 0)
  | @insert j I hj ih => simpa only [Finset.sum_insert hj] using (h j).add ih

theorem mul (hf : RegularScalar f) (hg : RegularScalar g)
    (hF : ∀ x, |f x| ≤ 1) (hG : ∀ x, |g x| ≤ 1) :
    RegularScalar (fun z => f z * g z) := by
  obtain ⟨⟨L, hl⟩, h₁⟩ := hf
  obtain ⟨⟨M, hm⟩, h₂⟩ := hg
  refine ⟨⟨L+M, LipschitzWith.of_dist_le_mul fun x y => ?_⟩, fun z => (h₁ z).mul (h₂ z)⟩
  rw [NNReal.coe_add, add_mul, Real.dist_eq]
  apply (abs_sub_le _ (f y * g x) _).trans
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, ← Real.dist_eq, ← Real.dist_eq]
  exact add_le_add ((mul_le_of_le_one_right dist_nonneg (hG x)).trans (hl.dist_le_mul x y))
    ((mul_le_of_le_one_left dist_nonneg (hF y)).trans (hm.dist_le_mul x y))

end RegularScalar

variable {A : Type} [Fintype A] {r m : ℝ} {F : Sensor A}

def Sensor.Regular (F : Sensor A) (r m : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (f : I → RealTest) (K : (I → ℝ) → Law A),
    (∀ i, HasCompactSupport ⇑(f i) ∧ tsupport ⇑(f i) ⊆ Metric.ball 0 r) ∧
    (∀ b, RegularScalar (fun z => (K z).mass b)) ∧
    (∀ z b, m ≤ (K z).mass b) ∧ ∀ ω, F.read ω = K (fun i => ω (f i))

theorem Sensor.Regular.lower (h : F.Regular r m) (ω : TemperedField) (b : A) :
    m ≤ (F.read ω).mass b := by
  obtain ⟨_, _, _, _, _, _, hx, he⟩ := h
  rw [he]
  exact hx _ _

theorem Sensor.Regular.repair (h : F.Regular r m) (q : Repair A) :
    ∃ c > 0, (F.repair q).Regular r c := by
  obtain ⟨I, hI, f, K, hf, hK, _, he⟩ := h
  obtain ⟨c, hc, hfloor⟩ := q.uniform_floor
  refine ⟨c, hc, I, hI, f, fun z => q.apply (K z), hf, ?_,
    fun z => hfloor (K z), fun ω => congrArg q.apply (he ω)⟩
  intro b
  have hw : RegularScalar (fun z => (K z).weight q.keep) :=
    RegularScalar.sum q.keep (fun i z => (K z).mass i) hK
  exact ((hK b.val).const_mul (1-q.fresh)).add
    (((RegularScalar.const 1).sub (hw.const_mul (1-q.fresh))).mul_const (q.coin.mass b))

theorem Sensor.Regular.weaken (h : F.Regular r m) {R d : ℝ} (hr : r ≤ R) (hd : d ≤ m) :
    F.Regular R d := by
  obtain ⟨I, hI, f, K, hf, hK, hx, he⟩ := h
  exact ⟨I, hI, f, K, fun i => ⟨(hf i).1, (hf i).2.trans (Metric.ball_subset_ball hr)⟩,
    hK, fun z b => hd.trans (hx z b), he⟩

end UniqueCFT.Report
end
