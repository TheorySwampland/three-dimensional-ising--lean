module

public import UniqueCFT.Lattice.Report.Null.Resampling.Output
public import UniqueCFT.Lattice.Report.Null.Series
import Mathlib.Tactic.Positivity

/-! The scalar action preserves rapid localization, acts polynomially
in every spatial seminorm and preserves rapid sequences. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D
open scoped Classical

variable {Y : Type} [Fintype Y] {M : Row Y}

def RegularRow (M : Row Y) : Prop := ∃ r d C, VariationBound M r d C

namespace RegularRow

variable (h : RegularRow M)

theorem mem (k : ℕ) (f : ↥(localized Y)) (h : RegularRow M) :
    action M k f.val ∈ localized Y := by
  obtain ⟨_,_,_,hm⟩ := h
  exact hm.localized k f

def scalar (h : RegularRow M) (k : ℕ) : Module.End ℝ ↥(localized Y) where
  toFun f := ⟨action M k f.val,h.mem k f⟩
  map_add' f g := by
    refine Subtype.ext (funext fun x => ?_)
    change action M k (f.val + g.val) x = action M k f.val x + action M k g.val x
    simp only [action,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    refine Subtype.ext (funext fun x => ?_)
    change action M k (c • f.val) x = c * action M k f.val x
    simp only [action,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]

theorem scalar_apply (k : ℕ) (f : ↥(localized Y)) :
    (h.scalar k f).val = action M k f.val := rfl

theorem polynomial (p : ℕ) :
    ∃ d : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ (k : ℕ) (f : ↥(localized Y)),
      gauge p (h.scalar k f) ≤ D * (1+(k:ℝ))^d * gauge d f := by
  obtain ⟨_,d,_,ht⟩ := h
  obtain ⟨D,hD,hd⟩ := ht.polynomial p
  refine ⟨d+p,D,hD,fun k f => ?_⟩
  rw [Nat.add_comm d p]
  have hg : 0 ≤ gauge (p+d) f := apply_nonneg _ _
  refine gauge_le _ _ (by positivity) fun z => ?_
  rw [Nat.add_comm p d]
  have hz := hd k f z
  rw [Nat.add_comm p d] at hz
  exact hz

omit [Fintype Y] in
private theorem sequence_bound {u : ℕ → ↥(localized Y)} (hu : u ∈ fast Y) (d p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, (1+(k:ℝ))^d * gauge p (u k) ≤ C := by
  obtain ⟨C,hC,hc⟩ := hu d p
  refine ⟨C,hC,fun k => ?_⟩
  rw [mul_comm,←le_div_iff₀ (by positivity)]
  refine gauge_le _ _ (by positivity) fun z => ?_
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact hc k z

theorem preserves : (localRapid Y).Preserves h.scalar := by
  intro u hu d p
  obtain ⟨e,D,hD,hd⟩ := h.polynomial p
  obtain ⟨C,hC,hc⟩ := sequence_bound hu (d+e) e
  refine ⟨D*C,by positivity,fun k z => ?_⟩
  refine (mul_le_mul_of_nonneg_left ((gauge_bound p _ z).trans (hd k (u k)))
    (by positivity)).trans ?_
  rw [mul_assoc,mul_left_comm,←mul_assoc ((1+(k:ℝ))^d),←pow_add]
  exact mul_le_mul_of_nonneg_left (hc k) hD

theorem kernel_iff (f : ↥(localized Y)) :
    f ∈ (localRapid Y).kernel h.scalar ↔ ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ x,
      (1+(k:ℝ))^N * |action M k f.val x| ≤ C := by
  constructor
  · intro hf N
    obtain ⟨C,hC,hc⟩ := sequence_bound hf N 0
    exact ⟨C,hC,fun k x => (mul_le_mul_of_nonneg_left
      (gauge_point 0 (h.scalar k f) x) (by positivity)).trans (hc k)⟩
  intro hf N p
  obtain ⟨_,d,_,ht⟩ := h
  obtain ⟨D,hD,hd⟩ := ht.weighted N p
  obtain ⟨C,hC,hc⟩ := hf (N+p)
  have hg : 0 ≤ gauge (d+N+p) f := apply_nonneg _ _
  refine ⟨2^(p+1)*C + D*gauge (d+N+p) f,by positivity,fun k z => ?_⟩
  have hp : 0 < (1+(k:ℝ))^(N+p) := by positivity
  have hb (x) : |action M k f.val x| ≤ C / (1+(k:ℝ))^(N+p) :=
    (le_div_iff₀' hp).mpr (hc k x)
  have hh := hd k f _ (div_nonneg hC hp.le) hb z
  rwa [mul_div_cancel₀ _ hp.ne'] at hh

end RegularRow
end UniqueCFT.Report.Null.Resampling
end
