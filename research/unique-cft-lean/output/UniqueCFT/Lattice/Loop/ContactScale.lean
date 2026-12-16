module

public import UniqueCFT.Lattice.Loop.ContactWindow
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Tactic.Ring

/-!
The finite contact term of the original angular experiment as a sum
of two separated informations and nine conditional informations. Every
set in the latter expression has fixed physical radii before sampling.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Metric Set UniqueCFT.Geometry

variable {S : Finset Site → ℝ} {M N R r d : ℝ}

theorem magnify_region (hN : 0 < N) (d r a b : ℝ) :
    magnify N (region d r a b) = region (N*d) (N*r) a b := by
  have he (θ : ℝ) : N • orbit d θ = orbit (N*d) θ := by
    rw [orbit,orbit,Complex.real_smul,Complex.ofReal_mul,mul_assoc]
  ext z
  rw [mem]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨θ,hθ,hd⟩ := mem.mp hx
    refine ⟨θ,hθ,?_⟩
    rw [← he,dist_smul₀,Real.norm_eq_abs,abs_of_pos hN]
    exact mul_lt_mul_of_pos_left hd hN
  rintro ⟨θ,hθ,hd⟩
  have ht : z ∈ (N • ·) '' ball (orbit d θ) r := by
    rw [Metric.smul_image_ball hN.ne',he,Real.norm_eq_abs,abs_of_pos hN]
    exact hd
  obtain ⟨x,hx,hx'⟩ := ht
  exact ⟨x,mem.mpr ⟨θ,hθ,hx⟩,hx'⟩

theorem magnify_ball_zero (hN : 0 < N) (R : ℝ) :
    magnify N (ball 0 R) = ball 0 (N*R) := by
  rw [magnify,Metric.smul_image_ball hN.ne',smul_zero,Real.norm_eq_abs,abs_of_pos hN]

def sampledPair (S : Finset Site → ℝ) (N : ℝ) (A B : Set ℂ) :=
  Curve.reading S N (A ∩ B) (A \ B) (B \ A)

theorem sampledPair_eq (S : Finset Site → ℝ) (hN : 0 < N) (A B : Set ℂ) :
    sampledPair S N A B = (pair (magnify N A) (magnify N B)).info (planeReading S) := by
  have hi := smul_right_injective ℂ hN.ne'
  simp only [sampledPair,Curve.reading,magnify,image_inter hi,image_sdiff hi,
    Segment.info,pair]

def sampledRing (S : Finset Site → ℝ) (N R r : ℝ) :=
  exteriorCost S (magnify N (ball 0 R)) (magnify N (ball 0 (R+2*r)))

def sampledQuarter (S : Finset Site → ℝ) (N R r : ℝ) :=
  Curve.pairMean S N (loopQuarter R r 1) (loopQuarter R r (-1))

def sampledGap (S : Finset Site → ℝ) (N R r : ℝ) :=
  sampledPair S N (long₁ (R+r) r) (long₂ (R+r) r)

def sampledStep (S : Finset Site → ℝ) (N R r : ℝ) (j : ℕ) :=
  sampledPair S N (stepFirst (R+r) r j) (stepSecond (R+r) r j)

def sampledContact (S : Finset Site → ℝ) (N R r : ℝ) :=
  sampledQuarter S N R r + sampledRing S N R r - sampledGap S N R r -
    2 * ∑ j ∈ Finset.Ico (4 : ℕ) 12, (12-(j:ℝ)) * sampledStep S N R r j

theorem sampledQuarter_eq (S : Finset Site → ℝ) (hN : 0 < N) (hd : 0 < R+r) :
    sampledQuarter S N R r =
      mutualInfo (planeReading S) (loopQuarter (N*R) (N*r) 1) (loopQuarter (N*R) (N*r) (-1)) := by
  have hm : 0 < N*R+N*r := (mul_add N R r) ▸ mul_pos hN hd
  rw [sampledQuarter,Curve.pairMean,loopQuarter,loopQuarter,← path₀ hd,← path₂ hd,
    ← region,← region,magnify_region hN,magnify_region hN,mul_add,region,region,
    path₀ hm,path₂ hm]
  rfl

theorem sampledStep_eq (S : Finset Site → ℝ) (hN : 0 < N) (R r : ℝ) (j : ℕ) :
    sampledStep S N R r j = (piece (N*R+N*r) (N*r) j).info (planeReading S) := by
  rw [sampledStep,sampledPair_eq S hN,stepFirst,stepSecond,
    magnify_region hN,magnify_region hN,mul_add]
  rfl

theorem sampledGap_eq (S : Finset Site → ℝ) (hN : 0 < N) (R r : ℝ) :
    sampledGap S N R r = (pair (long₁ (N*R+N*r) (N*r))
      (long₂ (N*R+N*r) (N*r))).info (planeReading S) := by
  rw [sampledGap,sampledPair_eq S hN,long₁,long₂,magnify_region hN,magnify_region hN,mul_add]
  rfl

theorem sampledRing_eq (S : Finset Site → ℝ) (hN : 0 < N) (R r : ℝ) :
    sampledRing S N R r = exteriorCost S (ball 0 (N*R)) (ball 0 (N*R+2*(N*r))) := by
  rw [sampledRing,magnify_ball_zero hN,magnify_ball_zero hN,
    show N*(R+2*r) = N*R+2*(N*r) by ring]

theorem sampledContact_eq (hb : SiteBound S M) (hN : 0 < N) (hR : 0 < R) (hr : 0 < r)
    (h : Gap (N*R+N*r) (N*r)) :
    sampledContact S N R r = (actual S h).observable := by
  rw [sampledContact,sampledQuarter_eq S hN (add_pos hR hr),sampledRing_eq S hN,
    sampledGap_eq S hN,← planeReading_ring hb (mul_pos hN hR) (mul_pos hN hr)]
  simp_rw [sampledStep_eq S hN]
  rw [LoopEntropy.observable,LoopEntropy.contact]
  change _ = mutualInfo _ (loopQuarter (N*R) (N*r) 1) (loopQuarter (N*R) (N*r) (-1)) +
    mutualInfo _ _ _ - conditional _ (loopQuarter (N*R) (N*r) 1 ∪
      loopQuarter (N*R) (N*r) (-1)) _ _ - _
  rw [h.base]
  rfl

end UniqueCFT.Entropy.Sweep.ArcLoop
end
