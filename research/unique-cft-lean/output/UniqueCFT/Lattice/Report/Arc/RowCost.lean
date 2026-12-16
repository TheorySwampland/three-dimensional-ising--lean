module

public import UniqueCFT.Lattice.Report.Arc.RowBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The difference of two consecutive rows, including two different
exterior records, is rapidly small against every localized input.
Its constant depends on one input seminorm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null
open scoped Classical

variable {Y : Type} {B C : ℝ} {j k M p : ℕ} {F : Row Y}

theorem local_scaled (hc : 0 ≤ C)
    (h : ∀ j m : ℕ, M*(m+1) ≤ j → ∀ (x e e' : Site → Y) (f : (Site → Y) → ℝ),
      Reads (box m) f → (∀ y, |f y| ≤ 1) →
        (1+(j:ℝ))^p * |F (j+1) x e f - F j x e' f| ≤ C)
    (x e e' : Site → Y) {f : (Site → Y) → ℝ} (hb : 0 ≤ B) (hf : ∀ y, |f y| ≤ B)
    (hs : f = 0 ∨ ∃ m, M*(m+1) ≤ j ∧ Reads (box m) f) :
    (1+(j:ℝ))^p * |F (j+1) x e f - F j x e' f| ≤ C*B := by
  rcases hs with rfl|⟨m,hm,hl⟩
  · simpa using mul_nonneg hc hb
  rcases hb.eq_or_lt with he|he
  · have hz : f = 0 := funext fun y => abs_nonpos_iff.mp ((hf y).trans he.ge)
    rw [hz]
    simpa using mul_nonneg hc hb
  have hh : Reads (box m) (B⁻¹ • f) := fun z w hzw => by
    rw [Pi.smul_apply,Pi.smul_apply,hl _ _ hzw]
  have ht := h j m hm x e e' _ hh (fun y => by
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr he),inv_mul_le_iff₀ he,mul_one]
    exact hf _)
  rwa [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub,abs_mul,
    abs_of_pos (inv_pos.mpr he),mul_left_comm,inv_mul_le_iff₀ he,mul_comm B C] at ht

theorem Regular.weighted (a : Y) (h : Regular M F) (p : ℕ) :
    ∃ q : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ (j : ℕ) (x e e' : Site → Y) (f : ↥(localized Y)),
      (1+(j:ℝ))^p * |F (j+1) x e f.val - F j x e' f.val| ≤ K * gauge q f := by
  obtain ⟨d,C,hC,hg⟩ := h.growth
  obtain ⟨D,hD,hd⟩ := h.decay p
  let q := p+d
  refine ⟨q,D+2*(C*2^d*(2*M:ℝ)^q),by positivity,?_⟩
  intro j x e e' f
  obtain ⟨g,hs,hb,he⟩ := local_part h.pos a j q f
  have hq : 0 ≤ gauge q f := apply_nonneg _ _
  have hc := local_scaled hD hd x e e' hq hb hs
  have hv := grow_scaled (p := p) hC hg (le_refl (j+1)) x e (by positivity) he
  have hw := grow_scaled (p := p) hC hg (Nat.le_succ j) x e' (by positivity) he
  let A := F (j+1) x e
  let T := F j x e'
  have hh : A f.val - T f.val = (A g - T g) + (A (f.val-g) - T (f.val-g)) := by
    rw [map_sub,map_sub]
    ring
  rw [hh]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl
    (abs_sub _ _))) (by positivity : 0 ≤ (1+(j:ℝ))^p)).trans ?_
  rw [mul_add,mul_add]
  exact (add_le_add hc (add_le_add hv hw)).trans_eq (by ring)

end UniqueCFT.Report.Arc
end
