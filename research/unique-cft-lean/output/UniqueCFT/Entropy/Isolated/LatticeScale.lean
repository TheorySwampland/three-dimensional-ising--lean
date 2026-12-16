module

public import UniqueCFT.Entropy.Isolated.LatticeBound
import Mathlib.Tactic.Ring

/-! Dilation of the finite marked windows and of the forbidden region
for preceding marks. Positive scales are arbitrary real numbers. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Geometry.Pulse Sweep Set

variable {N : ℝ} {A B : Set ℂ}

private theorem magnify_of_preimage (hN : 0 < N) (h : ∀ z : ℂ, N • z ∈ B ↔ z ∈ A) :
    magnify N A = B := by
  refine Subset.antisymm (image_subset_iff.mpr fun z hz => (h z).mpr hz) ?_
  intro z hz
  exact ⟨N⁻¹ • z,(h _).mp ((smul_inv_smul₀ hN.ne' z).symm ▸ hz),smul_inv_smul₀ hN.ne' z⟩

theorem magnify_capWidth (hN : 0 < N) (a u : ℝ) :
    capWidth (N*a) (N*u) = N * capWidth a u := by
  rw [capWidth,capWidth,← mul_sub,show N*u*(N*(a-u)) = N^2*(u*(a-u)) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hN.le]

theorem magnify_cap (hN : 0 < N) (R L : ℝ) :
    magnify N (capWindow (2*R) L) = capWindow (2*(N*R)) (N*L) := by
  rw [show 2*(N*R) = N*(2*R) by ring]
  apply magnify_of_preimage hN
  intro z
  simp only [capWindow,mem_ofPred_eq,Complex.smul_re,Complex.smul_im,smul_eq_mul,
    magnify_capWidth hN,← mul_neg,← mul_add,mul_lt_mul_iff_right₀ hN,mul_pos_iff_of_pos_left hN]

theorem magnify_slice (hN : 0 < N) (L m d e : ℝ) :
    magnify N (slice L m d e) = slice (N*L) (N*m) (N*d) (N*e) := by
  apply magnify_of_preimage hN
  intro z
  simp only [slice,mem_ofPred_eq,Complex.smul_re,Complex.smul_im,smul_eq_mul,
    ← mul_sub,mul_lt_mul_iff_right₀ hN,mul_pos_iff_of_pos_left hN]

theorem magnify_prior (hN : 0 < N) (d e : ℝ) :
    magnify N (prior d e) = prior (N*d) (N*e) := by
  apply magnify_of_preimage hN
  intro z
  simp only [prior,mem_ofPred_eq,Complex.smul_re,Complex.smul_im,smul_eq_mul,
    ← mul_neg,mul_lt_mul_iff_right₀ hN,mul_pos_iff_of_pos_left hN]

theorem magnify_atX (hN : 0 < N) (x : ℝ) (A : Set ℂ) :
    magnify N (atX x A) = atX (N*x) (magnify N A) := by
  apply magnify_of_preimage hN
  intro z
  change N • z - ((N*x:ℝ) : ℂ) ∈ (fun z : ℂ => N • z) '' A ↔ z - (x:ℂ) ∈ A
  rw [show ((N*x:ℝ) : ℂ) = N • (x:ℂ) by simp [Complex.real_smul],← smul_sub]
  exact (smul_right_injective ℂ hN.ne').mem_set_image

theorem magnify_mono (N : ℝ) (h : A ⊆ B) : magnify N A ⊆ magnify N B :=
  image_mono h

theorem magnify_above (hN : 0 < N) (h : A ⊆ above 0) : magnify N A ⊆ above 0 := by
  rintro _ ⟨z,hz,rfl⟩
  change 0 < (N • z).im
  rw [Complex.smul_im,smul_eq_mul]
  exact mul_pos hN (h hz)

theorem magnify_disjoint (hN : 0 < N) (h : Disjoint A B) :
    Disjoint (magnify N A) (magnify N B) :=
  disjoint_image_image fun _ hx _ hy he =>
    disjoint_left.mp h hx ((smul_right_injective ℂ hN.ne' he).symm ▸ hy)

theorem magnify_margin (hN : 0 < N) {R m e : ℝ} (h : 2*R*e < m^2) :
    2*(N*R)*(N*e) < (N*m)^2 := by
  rw [mul_pow,show 2*(N*R)*(N*e) = N^2*(2*R*e) by ring]
  exact mul_lt_mul_of_pos_left h (sq_pos_of_pos hN)

variable {S : Finset Site → ℝ} {X : Set ℂ} {R L m d e b : ℝ}

theorem eraseCost_magnify_bound (hs : StripEntropy S b) (hb : BddAbove (stripRate S '' Ioi 0))
    (hN : 0 < N) (hL : 0 < L) (hm : 0 < m) (hd : m ≤ d) (he : 0 < e) (hr : e < R)
    (hsq : 2*R*e < m^2) (hX : Window X) (hB : Window B) (hx : X ⊆ slice L m d e)
    (hu : B ⊆ above 0) (hi : X ⊆ B) (hp : Disjoint (prior d e) B) :
    eraseCost S (magnify N (capWindow (2*R) L)) (magnify N X) -
      eraseCost S (magnify N B) (magnify N X) ≤
        (N*L)*(contactRate S (N*R) + stripGap S (2*(N*R)-N*e)) := by
  rw [magnify_cap hN]
  refine eraseCost_bound hs hb (mul_pos hN hL) (mul_pos hN hm)
    (mul_le_mul_of_nonneg_left hd hN.le) (mul_pos hN he) (mul_lt_mul_of_pos_left hr hN)
    (magnify_margin hN hsq) (hX.magnify hN) (hB.magnify hN) ?_
    (magnify_above hN hu) (magnify_mono _ hi) ?_
  · rw [← magnify_slice hN]
    exact magnify_mono _ hx
  · rw [← magnify_prior hN]
    exact magnify_disjoint hN hp

end UniqueCFT.Entropy.Isolated
end
