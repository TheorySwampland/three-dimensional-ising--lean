module

public import NonzeroQFT.ContactKernel
public import NonzeroQFT.ContactWickCount

/-! Both pair-level costs of a collision on record susceptibility scales. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open NonzeroQFT
open scoped Classical

private theorem sum_box_pair (S : Finset Site) (f : Site → Site → ℝ) :
    (∑ x : S, ∑ y : S, f x.val y.val) = ∑ x ∈ S, ∑ y ∈ S, f x y := by
  have hs (g : Site → ℝ) : (∑ x : S, g x.val) = ∑ x ∈ S, g x :=
    Finset.sum_attach S g
  calc
    _ = ∑ x : S, ∑ y ∈ S, f x.val y := Finset.sum_congr rfl (fun x _ => hs (f x.val))
    _ = _ := hs (fun x => ∑ y ∈ S, f x y)

/-- Both Wick collision costs are bounded by a mesh-independent constant times
the physical thickness, with one additional lattice spacing at the discrete cutoff. -/
theorem CriticalState.exists_contactWick_cost (ν : CriticalState) (R k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℕ, 0 < N → ∀ m : ℕ, m ≤ N →
      (∀ r : ℕ, 0 < r → r ≤ N → boxSusceptibility ν r / boxSusceptibility ν N ≤ (r : ℝ)/N) →
      let q := fun x y : ↥(box (R*N)) => contactKernel ν N x.val y.val
      let near := fun x y : ↥(box (R*N)) => y.val - x.val ∈ box m
      max (samePairMass q near) (crossPairMass q near) * (max 1 (pairMass q))^k ≤
        D * (((m : ℝ)+1)/N) := by
  obtain ⟨C, hC, hker⟩ := ν.exists_contactKernel_bounds R
  let S := 8 * (2*(R:ℝ)+1)^3 * C^2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  refine ⟨max C (4*S) * (max 1 C)^k, by positivity, ?_⟩
  intro N hN m hm hrec
  let V := ↥(box (R*N))
  let q (x y : V) := contactKernel ν N x.val y.val
  let near (x y : V) := y.val - x.val ∈ box m
  let t := ((m : ℝ)+1)/N
  have hNpos : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have ht₀ : 0 ≤ t := by dsimp [t]; positivity
  have ht₂ : t ≤ 2 := by
    apply (div_le_iff₀ hNpos).2
    have hmn : (m:ℝ) ≤ N := by exact_mod_cast hm
    have hone : (1:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hcube : t^3 ≤ 4*t := by
    calc
      _ = t^2 * t := pow_succ t 2
      _ ≤ 2^2 * t := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht₀ ht₂ 2) ht₀
      _ = _ := by ring
  obtain ⟨hrow, htotal, hclose⟩ := hker N hN
  have hr (x : V) : (∑ y : V, q x y) ≤ C / (N:ℝ)^3 := by
    simpa only [q, V, Finset.univ_eq_attach, Finset.sum_attach] using hrow x.val x.property
  have hP : pairMass q ≤ C := by
    exact (sum_box_pair _ (contactKernel ν N)).trans_le htotal
  have hA : samePairMass q near ≤ C*t := by
    unfold samePairMass
    dsimp only [near, q, V]
    let f (x y : Site) := if y-x ∈ box m then contactKernel ν N x y else 0
    have hadd : (∑ x : ↥(box (R*N)), ∑ y : ↥(box (R*N)), f x.val y.val) ≤ C * t :=
      (sum_box_pair _ f).trans_le (by simpa only [f, Finset.sum_filter] using hclose m hm hrec)
    convert hadd using 3
    dsimp only [f]
    split_ifs <;> rfl
  have hB : crossPairMass q near ≤ S*t^3 :=
    (box_pairMass_crossPairMass_le (m := m) hN hC.le
      (q := q) (fun x y => contactKernel_nonneg ν N x.val y.val) hr).2
  have hmax : max (samePairMass q near) (crossPairMass q near) ≤ max C (4*S) * t := by
    apply max_le
    · exact hA.trans (mul_le_mul_of_nonneg_right (le_max_left ..) ht₀)
    · calc
        _ ≤ S * (4*t) := hB.trans (mul_le_mul_of_nonneg_left hcube hS)
        _ = (4*S) * t := by ring
        _ ≤ max C (4*S) * t := mul_le_mul_of_nonneg_right (le_max_right ..) ht₀
  calc
    _ ≤ (max C (4*S) * t) * (max 1 C)^k :=
      mul_le_mul hmax (pow_le_pow_left₀ (le_max_left 1 _ |>.trans' zero_le_one)
        (max_le_max_left 1 hP) k) (by positivity) (by positivity)
    _ = _ := by ring

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
