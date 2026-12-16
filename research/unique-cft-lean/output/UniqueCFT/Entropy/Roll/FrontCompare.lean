module

public import UniqueCFT.Entropy.Roll.FrontPlace
public import UniqueCFT.Entropy.Roll.LinearStrip

/-! Use the enlarged terminal disk along the original lattice trajectory,
then pay for its initial value with a shorter normalized forward arc. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll.Front

open Real Set Metric ArcLoop Geometry.Roll
open Geometry (planeReading conditional)

variable {S : Finset Site → ℝ} {M D ρ d a b t s k κ x ψ N R r ℓ β : ℝ} {V : Set ℂ}

theorem front_conditional (hs : StripEntropy S M) (D a : ℝ) (hr : 0 < ρ)
    (hd : 0 < d) (hk : k ≤ 1) (b : ℝ) (hv : Window V) :
    conditional (planeReading S) (ball (orbit D a) ρ)
        (place D ρ a (frontSweep d k b)) (place D ρ a V) =
      Curve.reading S ρ (ball 0 1) (front d k b) V := by
  have hu := window_frontSweep hd hk b
  rw [tangent_conditional hs.translate D a hr hu hv,rescale_conditional hs hr hu hv,front]

theorem initial_in_front (hr : 0 < ρ) (he : D = ρ*d) (hp : 0 < d) (hk : 0 ≤ k)
    (hκ : 0 ≤ κ) (ha : a ≤ t) (ht : κ*(b-t) ≤ k*(t-a)) (hs : t ≤ s) :
    body D ρ κ a b s ⊆ place D ρ a (frontSweep d k (d*(s-a))) := by
  refine body_in_front hr he hp hk (ha.trans hs) ?_
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hs b) hκ).trans
    (ht.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hs _) hk))

theorem initial_cost (hs : StripEntropy S M) (hr : 0 < ρ) (he : D = ρ*d) (hp : 0 < d)
    (hk : k ∈ Icc 0 1) (ha : a ≤ t) (ht : κ*(b-t) ≤ k*(t-a)) (hv : Window V)
    (hi : Disjoint (place D ρ a (frontSweep d k (d*(t-a)))) (place D ρ a V)) :
    conditional (planeReading S) (ball (orbit D a) ρ) (body D ρ κ a b t) (place D ρ a V) ≤
      Curve.reading S ρ (ball 0 1) (front d k (d*(t-a))) V := by
  rw [← front_conditional hs D a hr hp hk.2 _ hv]
  exact conditional_le hs.submod (body_window _ _ _ _ _ _)
    (window_place hr _ _ (window_frontSweep hp hk.2 _)) (window_place hr _ _ hv)
    (initial ha) (body_in_front hr he hp hk.1 ha ht) hi

theorem compare (hs : StripEntropy S M) (hn : 0 < N) (hr : 0 < r)
    (hD : 0 < R+r) (hd : d = (R+r)/r)
    (hk : k ∈ Icc 0 1) (hκ : 0 < κ) (hβ : β ∈ Icc 0 κ)
    (hℓ : 0 ≤ ℓ) (hg : r+κ*ℓ ≤ 2*(R-κ*ℓ)) (hb : b ≤ π/2)
    (ha : 0 ≤ a) (ht : t = b-ℓ/(R+r)) (hat : a ≤ t) (hkt : κ*(b-t) ≤ k*(t-a))
    (hv : Window V) (hp : V ⊆ sweep d a)
    (hi : ∀ s ∈ Icc t b,
      Disjoint (place (N*R+N*r) (N*r) a (frontSweep d k (d*(s-a))))
        (place (N*R+N*r) (N*r) a V)) :
    Curve.reading S (N*r) (ball 0 1) (front d 0 (d*(b-a))) V ≤
      Curve.reading S (N*r) (ball 0 1) (front d k (d*(t-a))) V +
        ∫ x in (0:ℝ)..ℓ, interior S N (R-κ*x) (r+κ*x) b β := by
  have hρ := mul_pos hn hr
  have hd' : 0 < d := hd.symm ▸ div_pos hD hr
  have he : N*R+N*r = N*r*d := by rw [hd]; field_simp
  have ht' : t ≤ b := ht.trans_le (sub_le_self _ (div_nonneg hℓ hD.le))
  have hu : place (N*R+N*r) (N*r) a V ⊆ region (N*R+N*r) (N*r) 0 a :=
    (place_mono hp).trans_eq (placed_history hρ he a)
  rw [← front_conditional hs (N*R+N*r) a hρ hd' zero_le_one _ hv, ← placed_front hρ he hd']
  have hc := initial_cost hs hρ he hd' hk hat hkt hv (hi t ⟨le_rfl,ht'⟩)
  rw [ht] at hat hc
  refine (physical hs hn hD hr hκ hβ.1 hβ.2 hℓ hg ha hat hb (window_place hρ _ _ hv) hu ?_).trans ?_
  · intro s hs' z hz
    rw [← ht] at hs'
    have hsub := initial_in_front hρ he hd' hk.1 hκ.le (by rwa [ht] : a ≤ t) hkt hs'.1.le
    exact (disjoint_left.mp (hi s (Ioo_subset_Icc_self hs')) (hsub hz.2) hz.1).elim
  · rw [ht]
    exact add_le_add hc le_rfl

end UniqueCFT.Entropy.Sweep.Roll.Front
end
