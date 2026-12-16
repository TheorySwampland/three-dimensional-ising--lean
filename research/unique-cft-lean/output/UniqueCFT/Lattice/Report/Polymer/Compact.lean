module

public import UniqueCFT.Lattice.Report.Polymer.Complete
public import UniqueCFT.Lattice.Report.Polymer.Tail
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A ball of any strictly stronger weight is compact in the weaker
norm. First extract simultaneous limits for all finite restrictions.
The atomic control of truncation errors turns these into a Cauchy
subsequence for the weaker norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer.Space

open QFTModel.Ising3D Set Filter Metric
open Radial (pin cut)
open scoped Classical Topology

variable {A : Type} {r s C d : ℝ} [Fact (1 < r)]

theorem cut_dist {m k : ℕ} (hk : Cover 0 (around 0 m) k) (a : A) (h : r < s)
    {z v : Space A r}
    (hz : Controlled s (fun x => read r x z) C) (hv : Controlled s (fun x => read r x v) C)
    (hd : 0 ≤ d) (he : ∀ y : Radial.Table A m, dist (read r (pin a m y) z)
      (read r (pin a m y) v) ≤ d) :
    dist z v ≤ 2*(C+C)*(r/s)^m + r^k*d := by
  let f := fun x => read r x (z-v)
  have hf : Controlled s f (C+C) := by
    simpa only [f,map_sub,Pi.sub_def] using hz.sub hv
  have hc : Controlled r (fun x => f (cut a m x)) (r^k*d) := by
    refine Controlled.atom hk ?_ hd ?_
    · intro x y hxy
      have hh : (around 0 m).restrict x = (around 0 m).restrict y :=
        funext fun i => hxy i i.property
      rw [cut,cut,hh]
    intro x
    rw [show f (cut a m x) = _ from map_sub (read r (cut a m x)) z v,← dist_eq_norm]
    exact he _
  rw [dist_eq_norm]
  apply (controlled _ _).mp
  have hb := (hf.tail Fact.out h a m).add hc
  simpa only [Pi.add_def,sub_add_cancel,f] using hb

variable [Fintype A]

theorem cauchy_of_pin (a : A) (h : r < s) {z : ℕ → Space A r}
    (hz : ∀ n, Controlled s (fun x => read r x (z n)) C)
    (hp : ∀ m : ℕ, CauchySeq (fun n => fun y : Radial.Table A m => read r (pin a m y) (z n))) :
    CauchySeq z := by
  have hr : 0 < r := zero_lt_one.trans_le (lower r)
  have hs := hr.trans h
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr.le hs.le)
    ((div_lt_one hs).mpr h)).const_mul (2*(C+C))
  rw [mul_zero] at ht
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := (ht.eventually_lt_const (half_pos hε)).exists
  obtain ⟨k,hk⟩ := Cover.finite 0 (around 0 m)
  have hd : 0 < ε/2/r^k := by positivity
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hp m) _ hd
  refine ⟨N,fun i hi j hj => ?_⟩
  have hu := cut_dist hk a h (hz i) (hz j) hd.le (fun y =>
    (dist_le_pi_dist _ _ y).trans (hN i hi j hj).le)
  rw [mul_div_cancel₀ _ (pow_pos hr k).ne'] at hu
  exact hu.trans_lt ((add_lt_add_left hm _).trans_eq (add_halves ε))

theorem compact (h : r < s) (C : ℝ) :
    IsCompact {z : Space A r | Controlled s (fun x => read r x z) C} := by
  cases isEmpty_or_nonempty A with
  | inl he =>
    have hm : ({z : Space A r | Controlled s (fun x => read r x z) C} : Set _).Subsingleton :=
      fun _ _ _ _ => ext fun x => isEmptyElim (x 0)
    exact hm.isCompact
  | inr ha =>
    obtain ⟨a⟩ := ha
    apply isCompact_iff_isSeqCompact.mpr
    intro z hz
    have hs := (lower r).trans h.le
    have hC := Controlled.nonneg (hz 0) (zero_le_one.trans hs)
    let F (n m : ℕ) := fun y : Radial.Table A m => read r (pin a m y) (z n)
    let K := Set.pi univ (fun m : ℕ => closedBall (0 : Radial.Table A m → ℂ) C)
    have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
    have hF (n) : F n ∈ K := by
      intro m _
      rw [mem_closedBall,dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg hC).mpr fun y =>
        Controlled.norm_le (hz n) hs (pin a m y)
    obtain ⟨_,_,φ,hφ,hv⟩ := hK.tendsto_subseq hF
    have hu : CauchySeq (z ∘ φ) := cauchy_of_pin a h (fun n => hz (φ n))
      (fun m => (tendsto_pi_nhds.mp hv m).cauchySeq)
    obtain ⟨v,ht⟩ := cauchySeq_tendsto_of_complete hu
    exact ⟨v,(closed_ball s C).mem_of_tendsto ht (.of_forall fun n => hz (φ n)),φ,hφ,ht⟩

theorem restrict_compact [Fact (1 < s)] (h : r < s) :
    IsCompactOperator (restrict (A := A) h.le) := by
  refine (isCompactOperator_iff_image_closedBall_subset_compact _ zero_lt_one).mpr
    ⟨_,compact h 1,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [mem_closedBall,dist_zero_right] at hz
  exact (z.controlled _).mpr hz

end UniqueCFT.Report.Polymer.Space
end
