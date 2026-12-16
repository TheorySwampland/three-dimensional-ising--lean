module

public import UniqueCFT.Geometry.Sector.Level.Cost
import Mathlib.Tactic.Linarith

/-! A change strictly inside one cell costs the same in any profile
which is flat there. The exterior may contain two disconnected pieces.
Only the original two ordered pieces identity is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Level

open Filter Set
open scoped Topology

variable {H : (ℝ → ℝ) → ℝ} {a b c d z : ℝ} {F G : ℝ → ℝ} {A B : Set ℝ}

def Isolated (A B : Set ℝ) : Prop :=
  ∀ {H : (ℝ → ℝ) → ℝ} {c d : ℝ} {F G : ℝ → ℝ},
    Laws H → 0 < c → Band c d F → Band c d G →
    (∀ x ∈ A, F x = c) → (∀ x ∉ B, G x = c) →
    cost H c (F ⊔ G) = cost H c F + cost H c G

theorem isolated_lower {a b : ℝ} (h : a < b) : Isolated (Iio b) (Iic a) := by
  intro H c d F G hH hc hf hg hF hG
  obtain ⟨x,hx,hx'⟩ := exists_between h
  obtain ⟨y,hy,hy'⟩ := exists_between hx'
  rw [sup_comm,add_comm]
  exact hH.cut hc hg hf hy (fun t ht => hG t (not_le.mpr (hx.trans_le ht)))
    (fun t ht => hF t (ht.trans_lt hy'))

theorem isolated_upper {a b : ℝ} (h : a < b) : Isolated (Ioi a) (Ici b) := by
  intro H c d F G hH hc hf hg hF hG
  obtain ⟨x,hx,hx'⟩ := exists_between h
  obtain ⟨y,hy,hy'⟩ := exists_between hx'
  exact hH.cut hc hf hg hy (fun t ht => hF t (hx.trans_le ht))
    (fun t ht => hG t (not_le.mpr (ht.trans_lt hy')))

theorem isolated_between {r s t u : ℝ} (hr : r < s) (hst : s ≤ t) (hu : t < u) :
    Isolated (Ioo r u) (Icc s t) := by
  intro H c d F G hH hc hf hg hF hG
  let L := restrict c (Iic r) F
  let R := restrict c (Ici u) F
  have hl : Band c d L := hf.restrict isClosed_Iic
  have hm : Band c d R := hf.restrict isClosed_Ici
  have he : F = L ⊔ R := by
    funext x
    rw [Pi.sup_apply]
    unfold L R
    rcases le_or_gt x r with hx | hx
    · rw [restrict_in (mem_Iic.mpr hx),restrict_out (not_le.mpr
        (((hx.trans_lt hr).trans_le hst).trans hu)),sup_eq_left.mpr (hf.bounds x).1]
    rw [restrict_out (not_le.mpr hx)]
    rcases le_or_gt u x with hy | hy
    · rw [restrict_in (mem_Ici.mpr hy),sup_eq_right.mpr (hf.bounds x).1]
    rw [restrict_out (not_le.mpr hy),sup_idem,hF x ⟨hx,hy⟩]
  obtain ⟨x,hx,hx'⟩ := exists_between hr
  obtain ⟨y,hy,hy'⟩ := exists_between hx'
  obtain ⟨z,hz,hz'⟩ := exists_between hu
  obtain ⟨w,hw,hw'⟩ := exists_between hz'
  have hxy := hy.trans ((hy'.trans_le hst).trans (hz.trans hw))
  have hL : ∀ j, x ≤ j → L j = c :=
    fun _ hj => restrict_out (not_le.mpr (hx.trans_le hj))
  have hR : ∀ j, j ≤ w → R j = c :=
    fun _ hj => restrict_out (not_le.mpr (hj.trans_lt hw'))
  have hG₁ : ∀ j, j ≤ y → G j = c :=
    fun j hj => hG j (fun h => (hj.trans_lt hy').not_ge h.1)
  have hG₂ : ∀ j, z ≤ j → G j = c :=
    fun j hj => hG j (fun h => (hz.trans_le hj).not_ge h.2)
  have hLG : ∀ j, z ≤ j → (L ⊔ G) j = c := by
    intro j hj
    rw [Pi.sup_apply,hL j (by linarith only [hj,hy,hy',hst,hz]),hG₂ j hj,sup_idem]
  rw [he,sup_right_comm,
    hH.cut hc (hl.sup hg) hm hw hLG hR,hH.cut hc hl hg hy hL hG₁,
    hH.cut hc hl hm hxy hL hR,add_right_comm]

end UniqueCFT.Geometry.Sector.Level
end
