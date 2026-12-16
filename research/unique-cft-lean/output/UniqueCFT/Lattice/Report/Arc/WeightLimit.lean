module

public import UniqueCFT.Lattice.Report.Arc.Balance
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Positivity

/-! Uniformly bounded cutoffs tending to one may be removed from a
spatial series in each specified localization seminorm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Filter
open scoped Classical Topology

variable {Y : Type} {p : ℕ} {F : Site → ↥(localized Y)} {χ : ℕ → Site →₀ ℝ}

def pointSum (F : Site → ↥(localized Y)) (x : Site → Y) := ∑' i, (F i).val x

def TendsOne (χ : ℕ → Site →₀ ℝ) : Prop :=
  (∀ i, Tendsto (fun j => χ j i) atTop (𝓝 1)) ∧ ∃ C : ℝ, ∀ j i, |χ j i| ≤ C

theorem pointSum_probe (h : Summable (fun i => gauge p (F i))) (z : Probe Y) :
    HasSum (fun i => z.read (F i).val) (z.read (pointSum F)) := by
  have hs (x : Site → Y) : HasSum (fun i => (F i).val x) (pointSum F x) :=
    (h.of_norm_bounded (fun i => (Real.norm_eq_abs _).trans_le (gauge_point p (F i) x))).hasSum
  cases z with
  | point x => exact hs x
  | variation m x y he => exact (hs x).sub (hs y)

theorem weigh_probe (w : Site →₀ ℝ) (z : Probe Y) :
    HasSum (fun i => w i * z.read (F i).val) (z.read (weigh w F).val) := by
  let L := z.read.comp (localized Y).subtype
  have he : z.read (weigh w F).val = ∑ i ∈ w.support, w i * z.read (F i).val := by
    change L (weigh w F) = _
    simp only [weigh,map_sum,map_smul,smul_eq_mul,L,LinearMap.comp_apply,
      Submodule.subtype_apply]
  rw [he]
  exact hasSum_sum_of_ne_finset_zero fun i hi => by
    rw [Finsupp.notMem_support_iff.mp hi,zero_mul]

theorem weight_limit (hf : Summable (fun i => gauge p (F i))) (hχ : TendsOne χ) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ j (z : Probe Y),
      z.weight^p * |z.read (pointSum F - (weigh (χ j) F).val)| ≤ b j := by
  obtain ⟨hχ,C,hC⟩ := hχ
  let e := fun j i => |1-χ j i| * gauge p (F i)
  have he (j i) : ‖e j i‖ ≤ (1+C)*gauge p (F i) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (apply_nonneg _ _))]
    refine mul_le_mul_of_nonneg_right ?_ (apply_nonneg _ _)
    exact (abs_sub _ _).trans (add_le_add (abs_one.trans_le le_rfl) (hC j i))
  have ht := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := e) (g := fun _ => (0:ℝ))
    (hf.mul_left (1+C)) (fun i => by
      simpa only [e,sub_self,abs_zero,zero_mul] using
        ((tendsto_const_nhds (x := (1:ℝ))).sub (hχ i)).abs.mul_const (gauge p (F i))) (.of_forall he)
  simp only [tsum_zero] at ht
  refine ⟨_,ht,fun j z => ?_⟩
  have hh := (((pointSum_probe hf z).sub (weigh_probe (F := F) (χ j) z)).mul_left
    (z.weight^p))
  rw [map_sub,←abs_of_nonneg (pow_nonneg z.positive.le p),←abs_mul,←Real.norm_eq_abs,
    ←hh.tsum_eq]
  refine (norm_tsum_le_tsum_norm hh.summable.norm).trans
    (hh.summable.norm.tsum_le_tsum (fun i => ?_) ((hf.mul_left (1+C)).of_norm_bounded (he j)))
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg z.positive.le _),
    show z.read (F i).val - χ j i * z.read (F i).val =
      (1-χ j i) * z.read (F i).val by rw [sub_mul,one_mul],abs_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (gauge_bound p (F i) z) (abs_nonneg _)

end UniqueCFT.Report.Arc
end
