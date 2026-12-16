module

public import UniqueCFT.Geometry.Sector.WingDevelop
public import UniqueCFT.Geometry.Pulse.ArmSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single finite arm length reaches every modified direction of a
trimmed profile at all positive speeds up to the null limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Wing

open Wedge Pulse Set

variable {R L k : ℝ} {F : Profile} {p : Point} {f : Slice}

def CutBound (R : ℝ) (F : Profile) (p : Point) : Prop :=
  |p.2.2| ≤ R ∧ 0 < R+p.2.2 ∧ (R+p.2.2)*F (-p.2.1/(R+p.2.2)) ≤ 2*R

def Covers (R L : ℝ) (F : Profile) : Prop :=
  ∀ k : ℝ, 0 < k → |k| * R < 1 → ∀ p : Point, CutBound R F p →
    width R p.2.2 < |p.2.1| →
      |p.2.1| < width R p.2.2 + L + k*L*p.2.2

private theorem inside_roof (h : CutBound R unitRoof p) :
    |p.2.1| ≤ width R p.2.2 := by
  have hn := h.2.1
  have hi := h.2.2
  simp only [unitRoof,parabola,sub_zero,one_mul] at hi
  rw [width,Real.le_sqrt (abs_nonneg _) (by
    have ht := pow_le_pow_left₀ (abs_nonneg _) h.1 2
    rw [sq_abs] at ht
    exact sub_nonneg.mpr ht),sq_abs]
  field_simp at hi
  linarith only [hi]

theorem positive_bend (hk : |k| * R < 1) {u : ℝ} (hu : |u| ≤ R) : 0 < 1 + k*u := by
  have h := (mul_le_mul_of_nonneg_left hu (abs_nonneg k)).trans_lt hk
  rw [← abs_mul] at h
  linarith only [(abs_lt.mp h).1]

theorem depth_bound (hR : 0 < R) (hk : 0 < k) (hs : |k| * R < 1)
    {u : ℝ} (hu : |u| ≤ R) : R+u ≤ 2*R*(1+k*u) := by
  rcases le_total 0 u with h | h
  · linarith only [(abs_le.mp hu).2, mul_nonneg hR.le (mul_nonneg hk.le h)]
  rw [abs_of_pos hk] at hs
  linarith only [mul_le_mul_of_nonpos_right hs.le h,
    mul_nonneg hR.le (positive_bend (by rwa [abs_of_pos hk]) hu).le]

theorem exists_length (hR : 0 < R) (ht : Trimmed 1 1 0 F) :
    ∃ L : ℝ, 0 < L ∧ Covers R L F := by
  obtain ⟨δ, M, _, he⟩ := ht
  refine ⟨2*R*(|M|+1), by positivity, ?_⟩
  intro k hk hs p hp ho
  have hm : |-p.2.1/(R+p.2.2)| < M := by
    by_contra! hn
    have h := hp.2.2
    rw [he _ (Or.inr (by rwa [sub_zero]))] at h
    exact ho.not_ge (inside_roof ⟨hp.1,hp.2.1,h⟩)
  rw [abs_div,abs_neg,abs_of_pos hp.2.1] at hm
  have h₁ := (div_lt_iff₀ hp.2.1).mp (hm.trans ((le_abs_self M).trans_lt (lt_add_one _)))
  have h₂ := mul_le_mul_of_nonneg_left (depth_bound hR hk hs hp.1)
    (show 0 ≤ |M| + 1 by positivity)
  linarith only [h₁,h₂,show 0 ≤ width R p.2.2 from Real.sqrt_nonneg _]

theorem Covers.mono {J : Profile} (h : Covers R L F) (hle : F ≤ J) :
    Covers R L J := by
  intro k hk hs p hp
  exact h k hk hs p ⟨hp.1,hp.2.1,
    (mul_le_mul_of_nonneg_left (hle _) hp.2.1.le).trans hp.2.2⟩

theorem oriented {i : Bool} (h : width R p.2.2 < orient i p.2.1) :
    |p.2.1| = orient i p.2.1 := by
  have hp : 0 < orient i p.2.1 := lt_of_le_of_lt (Real.sqrt_nonneg _) h
  cases i
  · exact abs_of_neg (neg_pos.mp hp)
  exact abs_of_pos hp

theorem cap_sheet (R k : ℝ) (i : Bool) {u a : ℝ}
    (hu : |u| ≤ R) (ha : 0 < a) (hs : |k| * R < 1) :
    sheet R k (cap R i a (k*a) (k*a^2) u) := by
  have hd := positive_bend hs hu
  have ho : width R u < orient i (cap R i a (k*a) (k*a^2) u).2.1 := by
    simp only [cap,orient_twice]
    linarith only [mul_pos ha hd]
  right
  refine ⟨?_,?_⟩
  · rw [oriented (p := cap R i a (k*a) (k*a^2) u) ho]
    exact ho
  simp only [cap]
  have he (x : ℝ) : orient i x ^ 2 = x ^ 2 := by cases i <;> simp
  rw [he]
  rw [show k * ((width R u + a + k*a*u)^2 - width R u ^ 2) / (1+k*u) =
    2 * (k*a) * width R u + (k*a)^2 * u + k*a^2 from
      (div_eq_iff hd.ne').mpr (by ring)]
  ring

/-- The sweep parameter is recovered from the last two coordinates.
This works at the endpoints of the closed projection strip. -/
theorem Covers.cap (h : Covers R L F) (hk : 0 < k) (hs : |k| * R < 1)
    (hp : CutBound R F p) {i : Bool} (ho : width R p.2.2 < orient i p.2.1) :
    ∃ a ∈ Ioo 0 L, (Pulse.cap R i a (k*a) (k*a^2) p.2.2).2 = p.2 := by
  have ha := oriented ho
  have hd := positive_bend hs hp.1
  have hx := h k hk hs p hp (ha.symm ▸ ho)
  let a := (orient i p.2.1 - width R p.2.2)/(1+k*p.2.2)
  have hl : a < L := by
    rw [div_lt_iff₀ hd]
    linarith only [ha,hx]
  refine ⟨a,⟨div_pos (sub_pos.mpr ho) hd,hl⟩,?_⟩
  have he : a*(1+k*p.2.2) = orient i p.2.1 - width R p.2.2 := div_mul_cancel₀ _ hd.ne'
  have hw : width R p.2.2 + a + k*a*p.2.2 = orient i p.2.1 := by linarith only [he]
  simp only [Pulse.cap,hw,orient_twice]

theorem sheet_unique {q : Point} (hp : sheet R k p) (hq : sheet R k q) (he : p.2 = q.2) :
    p = q := by
  refine Prod.ext ?_ he
  unfold sheet at hp
  rw [he] at hp
  rcases hp with h | h <;> rcases hq with g | g
  · exact h.1.trans g.1.symm
  · exact (g.1.not_ge h.2).elim
  · exact (h.1.not_ge g.2).elim
  exact h.2.trans g.2.symm

end UniqueCFT.Geometry.Sector.Wing
end
