module

public import StressTensor.IsingIII.Conservation.Contact.Weighted
public import StressTensor.IsingIII.Conservation.Boundary.Embed
public import StressTensor.IsingIII.Conservation.Physical.Main

/-! # Relative translations give a contact response -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation.Lattice

variable {N m : ℕ} {β : ℝ} {J : Fin 3 → Reading}

private def record (S : Set (Point N)) (X : Path N) : S → Bool :=
  fun p => atPoint X p.val

open scoped Classical in
private def matchTest (S : Set (Point N)) (Y : Path N) : Test N :=
  fun t x => if ∀ a, (t,a) ∈ S → x a = Y t a then 1 else 0

private theorem match_uses (S : Set (Point N)) (Y : Path N) : Uses S (matchTest S Y) := by
  intro t x y h
  have e : (∀ a, (t,a) ∈ S → x a = Y t a) ↔ (∀ a, (t,a) ∈ S → y a = Y t a) :=
    ⟨fun he a ha => (h a ha).symm.trans (he a ha), fun he a ha => (h a ha).trans (he a ha)⟩
  unfold matchTest
  by_cases hx : ∀ a, (t,a) ∈ S → x a = Y t a
  · rw [ite_eq_left hx, ite_eq_left (e.mp hx)]
  rw [ite_eq_right hx, ite_eq_right (mt e.mpr hx)]

open scoped Classical in
private theorem match_factors [NeZero N] (S : Set (Point N)) (X Y : Path N) :
    factors (matchTest S Y) X = if record S X = record S Y then 1 else 0 := by
  rw [factors]
  split
  next h =>
    apply Finset.prod_eq_one
    intro t _
    exact ite_eq_left fun a ha => congrFun h ⟨(t,a), ha⟩
  next h =>
    obtain ⟨⟨⟨t, a⟩, ha⟩, ht⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right fun he => ht (he a ha))

/-- Products of layer indicators span all probes depending on a set of
sites, without enlarging that set. -/
theorem reduce_to_products [NeZero N] {S : Set (Point N)} {G : Path N → ℝ} (hG : Observes S G)
    (f : Path N → ℝ) (h : ∀ g, Uses S g → ∑ X, factors g X * f X = 0) :
    ∑ X, G X * f X = 0 := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (record S) (fun X => G X * f X)]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : ∃ Y, record S Y = b
  · obtain ⟨Y, rfl⟩ := hb
    have he : (∑ X : Path N with record S X = record S Y, f X) = 0 := by
      simpa only [match_factors, ite_mul, one_mul, zero_mul, Finset.sum_filter] using
        h _ (match_uses S Y)
    rw [← mul_zero (G Y), ← he, Finset.mul_sum]
    refine Finset.sum_congr rfl fun X hX => ?_
    have hr := (Finset.mem_filter.mp hX).2
    rw [hG X Y (fun p hp => congrFun hr ⟨p, hp⟩)]
  exact Finset.sum_eq_zero fun X hX => False.elim (hb ⟨X, (Finset.mem_filter.mp hX).2⟩)

theorem periodic_test (hβ : 0 < β) (hJ : ∀ i, Reads (cube m) (J i))
    (hc : Contact β m (divergence J)) : PeriodicTest β m J := by
  intro N _ hN S G w hG hf
  obtain ⟨L⟩ := slice_nonempty (N := N) hβ
  simp only [total, periodicResponse, mul_assoc]
  apply reduce_to_products hG
  intro g hg
  simpa only [total, periodicResponse, mul_assoc] using L.product_test hN hJ hc hg hf

theorem relative_at (hβ : 0 < β) (hJ : ∀ i, Reads (cube m) (J i))
    (hc : Contact β m (divergence J)) {K : ℕ} {S V : Finset Loc}
    {G : Reading} {v : Loc → ℝ} (hS : S ⊆ cube K) (hV : V ⊆ cube K)
    (hG : Reads S G) (hv : ∀ p, p ∉ V → v p = 0) (hf : Flat (margin m) S v) :
    Contact β (K + margin m) (response J G V v) :=
  contact_response_at (periodic_test hβ hJ hc) hJ hS hV hG hv hf

/-- The weighted response is itself contact, for any collection of
independently translated, separated probe regions. -/
theorem relative_contact (hβ : 0 < β) (hJ : ∀ i, Reads (cube m) (J i))
    (hc : Contact β m (divergence J)) {S V : Finset Loc} {G : Reading} {v : Loc → ℝ}
    (hG : Reads S G) (hv : ∀ p, p ∉ V → v p = 0) (hf : Flat (margin m) S v) :
    ∃ L : ℕ, Contact β L (response J G V v) :=
  relative_of_periodic (periodic_test hβ hJ hc) hJ hG hv hf

theorem relative : RelativeContact := by
  intro β hb m J hJ hc S V G v hG hv hf
  exact relative_contact hb hJ hc hG hv hf

end StressTensor.IsingIII.Conservation.Lattice
