module

public import UniqueCFT.Entropy.Inner.Radial.Region
import Mathlib.Tactic.Linarith

/-! A contact at a smooth point determines the unique supporting
angle. This separates all the moving open arcs, including contacts
at different radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open Set Real Metric Geometry Geometry.Polygon

variable {n : ℕ} {q s t r θ φ : ℝ} {z : ℂ} {k j : Fin (2*n)}

private theorem turn_range (hn : 2 ≤ n) (k : Fin (2*n)) :
    ((k.val : ℝ) + 1) * turn n ≤ 2*π := by
  have ha : ↑k.val + (1 : ℝ) ≤ (↑(2*n) : ℝ) := by exact_mod_cast k.isLt
  have he : (↑(2*n) : ℝ) * turn n = 2*π := by
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc,turn_mul (show 0 < n by omega)]
  exact (mul_le_mul_of_nonneg_right ha (turn_half hn).1.le).trans_eq he

theorem spun_unique_normal (hn : 2 ≤ n) (hr : 0 < r) (hq : r ≤ q)
    (hθ : θ ∈ Ioo 0 (turn n)) (hφ : φ ∈ Icc 0 (turn n))
    (he : radialSupport n q r φ ≤ support (φ + j.val * turn n) (spun n k.val q r θ)) :
    k = j ∧ θ = φ := by
  let x := θ + k.val * turn n
  let y := φ + j.val * turn n
  have hp := (turn_half hn).1
  have hx : x ∈ Ioo 0 (2*π) := by
    refine ⟨add_pos_of_pos_of_nonneg hθ.1 (mul_nonneg (Nat.cast_nonneg _) hp.le),?_⟩
    unfold x
    linarith only [turn_range hn k,hθ.2]
  have hy : y ∈ Icc 0 (2*π) := by
    refine ⟨add_nonneg hφ.1 (mul_nonneg (Nat.cast_nonneg _) hp.le),?_⟩
    unfold y
    linarith only [turn_range hn j,hφ.2]
  have hh := he.trans (spun_support_bound hn k.val j.val hr hq θ hφ)
  change support φ _ + r ≤ support φ _ + r * cos (y-x) at hh
  have heq : cos (y-x) = 1 := le_antisymm (cos_le_one _)
    (le_of_mul_le_mul_left (by linarith only [hh]) hr)
  have hd : y - x = 0 := (cos_eq_one_iff_of_lt_of_lt
    (by linarith only [hy.1,hx.2]) (by linarith only [hy.2,hx.1])).mp heq
  unfold x y at hd
  rcases lt_trichotomy k.val j.val with h|h|h
  · have hu : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_right hu hp.le, hθ.2,hφ.1,hd]
  · rw [h] at hd
    exact ⟨Fin.ext h, by linarith only [hd]⟩
  · have hu : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_right hu hp.le, hθ.1,hφ.2,hd]

theorem spun_inside (hn : 2 ≤ n) (hs : 0 < s) (hr : s < r) (hq : r ≤ q)
    (k : Fin (2*n)) (hθ : θ ∈ Ioo 0 (turn n)) :
    spun n k.val q r θ ∈ centered n q s := by
  have hp := hs.trans hr
  refine (centered_iff_support hn hs (hr.le.trans hq)).mpr fun j φ hφ => ?_
  by_contra! hh
  obtain ⟨rfl,rfl⟩ := spun_unique_normal (k := k) (j := j) hn hp hq hθ hφ
    ((radialSupport_anti hn hφ q hr.le).trans hh)
  rw [support_spun] at hh
  exact (radialSupport_strict hn hθ q hr).not_ge hh

/-- Piece of the radial shell with normal in the k-th open arc. -/
def radialPiece (n : ℕ) (q s t : ℝ) (k : Fin (2*n)) : Set ℂ :=
  rotation (cycle n ^ k.val) '' (radialChart n q '' (Ioc s t ×ˢ Ioo 0 (turn n)))

theorem radialPiece_subset (hn : 2 ≤ n) (hs : 0 < s) (hq : t ≤ q)
    (k : Fin (2*n)) :
    radialPiece n q s t k ⊆ centered n q s \ centered n q t := by
  rintro _ ⟨_,⟨⟨r,θ⟩,⟨⟨h₁,h₂⟩,hθ⟩,rfl⟩,rfl⟩
  refine ⟨spun_inside hn hs h₁ (h₂.trans hq) k hθ,?_⟩
  intro hz
  exact spun_outside hn k.val (Ioo_subset_Icc_self hθ) q r
    (centered_antitone hn (hs.trans h₁) h₂ hq hz)

theorem radialPiece_disjoint (hn : 2 ≤ n) (hs : 0 < s) (hq : t ≤ q) :
    Pairwise (fun i j : Fin (2*n) => Disjoint (radialPiece n q s t i) (radialPiece n q s t j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨_,⟨⟨r,θ⟩,⟨hr,hθ⟩,rfl⟩,rfl⟩ ⟨_,⟨⟨u,φ⟩,⟨hu,hφ⟩,rfl⟩,he⟩
  change spun n j.val q u φ = spun n i.val q r θ at he
  have hr' : 0 < r := hs.trans hr.1
  have hu' : 0 < u := hs.trans hu.1
  have hrq : r ≤ q := hr.2.trans hq
  have huq : u ≤ q := hu.2.trans hq
  rcases lt_trichotomy r u with h|h|h
  · exact spun_outside hn i.val (Ioo_subset_Icc_self hθ) q r
      (he ▸ spun_inside hn hr' h huq j hφ)
  · subst u
    exact hij (spun_unique_normal (k := i) (j := j) hn hr' hrq hθ
      (Ioo_subset_Icc_self hφ) (by rw [← he, support_spun])).1
  · exact spun_outside hn j.val (Ioo_subset_Icc_self hφ) q u
      (he.symm ▸ spun_inside hn hu' h hrq i hθ)

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
