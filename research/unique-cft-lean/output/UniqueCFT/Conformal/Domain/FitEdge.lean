module

public import UniqueCFT.Conformal.Domain.Fits

/-! Translating the edge boxes. Their widths are independent of the
bounded family and of the real translation. The bound on the location
depends only on the size of the prescribed compact set. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Fits

open QFTInfra.Foundation QFTInfra.WightmanAxiom Set Filter Axes UniqueCFT.Modular
open scoped Topology

private theorem interval {p a z d r L : ℝ}
    (hr : 0 < r) (hd : d ≤ r) (hL : |p| + |a| + |z| + r + 1 ≤ L) :
    ∃ J : Interval d L, ∀ x ∈ Ioo J.left J.right, |x+a+z-p| < r := by
  have he : |p-a-z| ≤ |p| + |a| + |z| :=
    (abs_sub _ _).trans (add_le_add_left (abs_sub p a) _)
  have hl : |p-a-z-r| + 1 ≤ L := by
    have h := abs_sub (p-a-z) r
    rw [abs_of_pos hr] at h
    linarith
  have hu : |p-a-z+r| + 1 ≤ L := by
    have h := abs_add_le (p-a-z) r
    rw [abs_of_pos hr] at h
    linarith
  refine ⟨⟨p-a-z-r, p-a-z+r, by linarith, hl, hu⟩, ?_⟩
  intro x hx
  change p-a-z-r < x ∧ x < p-a-z+r at hx
  rw [abs_lt]
  constructor <;> linarith [hx.1, hx.2]

variable {R : WightmanFamily 2} {M N : VonNeumannAlgebra (GNS.space R)}

theorem edge (h : Fits M N) (B : ℝ) (hB : 0 < B) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
      ∀ d L : ℝ, d ≤ δ → K ≤ L →
      ∀ A ∈ M, ∀ a b c z : ℝ, |a| ≤ B → |b| ≤ B → |c| ≤ B → |z| ≤ 1 →
      EdgeBox (vacuumPairs N (GNS.vacuum R))
        ((heatTube R).orbit ((realFrame R).move a b c (A (GNS.vacuum R))) z)
        ((heatTube R).orbit ((realFrame R).move a b c (star A (GNS.vacuum R))) z) d L := by
  obtain ⟨p, q, u, r, hr, hb⟩ := h.box
  refine ⟨r, |p|+|q|+|u|+B+1+r+1, hr, by positivity, ?_⟩
  intro d L hd hL A ha a b c z h₁ h₂ h₃ hz
  obtain ⟨J, hj⟩ := interval (p := p) (a := a) (z := z) (L := L) hr hd
    (by linarith [abs_nonneg q, abs_nonneg u])
  obtain ⟨K, hk⟩ := interval (p := q) (a := b) (z := z) (L := L) hr hd
    (by linarith [abs_nonneg p, abs_nonneg u])
  obtain ⟨I, hi⟩ := interval (p := u) (a := c) (z := z) (L := L) hr hd
    (by linarith [abs_nonneg p, abs_nonneg q])
  refine ⟨J, K, I, ?_⟩
  intro x hx y hy t ht
  rw [Axes.orbit, Axes.orbit]
  exact pair _ (hb _ _ _ (hj x hx) (hk y hy) (hi t ht)) ha

theorem double_edge (h : Fits M N) (h' : Fits M N.commutant) (B : ℝ) (hB : 0 < B) :
    ∃ d L : ℝ, 0 < d ∧ 0 < L ∧
      ∀ A ∈ M, ∀ a b c z : ℝ, |a| ≤ B → |b| ≤ B → |c| ≤ B → |z| ≤ 1 →
      let F := (heatTube R).orbit ((realFrame R).move a b c (A (GNS.vacuum R))) z
      let G := (heatTube R).orbit ((realFrame R).move a b c (star A (GNS.vacuum R))) z
      EdgeBox (vacuumPairs N (GNS.vacuum R)) F G d L ∧
        EdgeBox (vacuumPairs N.commutant (GNS.vacuum R)) F G d L := by
  obtain ⟨d, L, hd, hL, halg⟩ := h.edge B hB
  obtain ⟨d', L', hd', _, hcom⟩ := h'.edge B hB
  refine ⟨min d d', max L L', lt_min hd hd', hL.trans_le (le_max_left _ _), ?_⟩
  intro A ha a b c z h₁ h₂ h₃ hz
  exact ⟨halg _ _ (min_le_left _ _) (le_max_left _ _) A ha a b c z h₁ h₂ h₃ hz,
    hcom _ _ (min_le_right _ _) (le_max_right _ _) A ha a b c z h₁ h₂ h₃ hz⟩

variable {A : ℕ → GNS.space R →L[ℂ] GNS.space R}
    {V : LocalAlgebra (GNS.vacuum R)} {f : ℝ → ℝ}

theorem realBoxes (h : Fits M V.algebra) (h' : Fits M V.algebra.commutant) (ha : ∀ j, A j ∈ M) :
    V.RealBoxes (heatTube R) A := by
  obtain ⟨d, L, hd, hL, hbox⟩ := h.double_edge h' 1 one_pos
  have hz : |(0 : ℝ)| ≤ 1 := by norm_num
  refine ⟨d, L, hd, hL, Eventually.of_forall fun j => ?_⟩
  simpa only [Axes.zero] using hbox (A j) (ha j) 0 0 0 0 hz hz hz hz

theorem uniformBox (h : Fits M N) (h' : Fits M N.commutant) (ha : ∀ j, A j ∈ M)
    (hf : ∀ s ∈ tsupport f, |s| ≤ 1) :
    UniformBox (realFrame R) (heatTube R)
      (vacuumPairs N (GNS.vacuum R)) (vacuumPairs N.commutant (GNS.vacuum R))
      (fun j => A j (GNS.vacuum R)) (fun j => star (A j) (GNS.vacuum R)) f := by
  intro B hB
  obtain ⟨d, L, hd, hL, hbox⟩ := h.double_edge h' B hB
  refine ⟨d, L, hd, hL, ?_⟩
  intro a h₁ b h₂ c h₃ j u hu hu' s hs
  apply hbox _ (ha j) a b c (u*s) (abs_lt.mpr h₁).le (abs_lt.mpr h₂).le (abs_lt.mpr h₃).le
  rw [abs_mul, abs_of_pos hu]
  exact (mul_le_of_le_one_right hu.le (hf s hs)).trans hu'

end UniqueCFT.Diamond.Domain.Fits
end
