module

public import UniqueCFT.Analysis.Rigidity.Velocity.Switch
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Parameterization of the piecewise affine velocity at the radii
of a geometric sequence. The selected time is independent of the
spatial evaluation point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Pass

open Set
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q R t : ℝ}

def onPiece (q R t : ℝ) (p : ℕ × ℝ) : Prop :=
  p.2 ∈ Icc (0:ℝ) 1 ∧ q^(p.1+1)*R ≤ t ∧ t ≤ q^p.1*R ∧
    t = q^p.1*R - p.2 * (q^p.1*R - q^(p.1+1)*R)

def curve (q R : ℝ) (U : ℕ → E → E) (t : ℝ) (x : E) :=
  if h : ∃ p, onPiece q R t p then
    interpolate h.choose.2 (U h.choose.1 x) (U (h.choose.1+1) x)
  else U 0 x

theorem exists_piece (hq : q ∈ Ioo (0:ℝ) 1) (hR : 0 < R) (ht : t ∈ Ioc (0:ℝ) R) :
    ∃ p, onPiece q R t p := by
  obtain ⟨i,hl,hu⟩ := exists_nat_pow_near_of_lt_one
    (div_pos ht.1 hR) ((div_le_one hR).mpr ht.2) hq.1 hq.2
  have ha := (lt_div_iff₀ hR).mp hl
  have hb := (div_le_iff₀ hR).mp hu
  have hp : 0 < q^i*R - q^(i+1)*R := sub_pos.mpr (ha.trans_le hb)
  refine ⟨(i,(q^i*R - t)/(q^i*R - q^(i+1)*R)),
    ⟨div_nonneg (sub_nonneg.mpr hb) hp.le,(div_le_one hp).mpr (sub_le_sub_left ha.le _)⟩,
    ha.le,hb,?_⟩
  dsimp only
  rw [div_mul_cancel₀ _ hp.ne',sub_sub_cancel]

theorem curve_piece (hq : q ∈ Ioo (0:ℝ) 1) (hR : 0 < R) (ht : t ∈ Ioc (0:ℝ) R)
    (U : ℕ → E → E) :
    ∃ i : ℕ, ∃ a ∈ Icc (0:ℝ) 1, q^(i+1)*R ≤ t ∧ t ≤ q^i*R ∧
      t = q^i*R - a * (q^i*R - q^(i+1)*R) ∧
      ∀ x, curve q R U t x = interpolate a (U i x) (U (i+1) x) := by
  have h := exists_piece hq hR ht
  obtain ⟨ha,hl,hu,he⟩ := h.choose_spec
  exact ⟨h.choose.1,h.choose.2,ha,hl,hu,he,fun _ => dite_eq_left h⟩

theorem curve_index (hq : q ∈ Ioo (0:ℝ) 1) (hR : 0 < R) (ht : t ∈ Ioc (0:ℝ) R)
    (U : ℕ → E → E) :
    ∃ i : ℕ, ∃ a ∈ Icc (0:ℝ) 1, q^(i+1)*R ≤ t ∧ t ≤ q^i*R ∧
      ∀ x, curve q R U t x = interpolate a (U i x) (U (i+1) x) := by
  obtain ⟨i,a,ha,hl,hu,_,he⟩ := curve_piece hq hR ht U
  exact ⟨i,a,ha,hl,hu,he⟩

end UniqueCFT.Rigidity.Velocity.Pass
end
