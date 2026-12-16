module

public import IsingI.Ordinary.Switch
import IsingI.Wire.GKS

/-! When the component avoids the target, both source sets lie outside
it. The interior then has vacuum weight, and Griffiths monotonicity on
the surviving graph bounds the exterior factors. -/

@[expose] public section
noncomputable section
namespace IsingI.BoxHit

open ConstructiveQFT.Model.Ising3D.ScalingLimit RandomCurrent
open Wire

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E) {D K W : Finset V} {w : V}

namespace Ordinary

/-- A source supported off the component leaves its interior weight unchanged. -/
theorem recordMass_factor (hw : w ∈ K) (hk : K ⊆ D) {p q : Source V}
    (hp : SupportedIn p (D \ K)) (hq : SupportedIn q (D \ K)) :
    recordMass g D w K p q =
      g.doubleBlock K w 0 0 * g.Z (D \ K) p * g.Z (D \ K) q := by
  simpa only [recordMass, Graph.two, Graph.root, zero_add] using!
    g.doubleBlock_factor hw hk hk (supportedIn_zero K) hp (supportedIn_zero K) hq

theorem parityMass_factor (hw : w ∈ K) (hk : K ⊆ D) (hW : W ⊆ D \ K) :
    parityMass g D w K W 0 0 =
      g.doubleBlock K w 0 0 * (∑ S ∈ subs W 0, g.Z (D \ K) (src S)) ^ 2 := by
  unfold parityMass
  rw [sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun R hR => ?_
  rw [add_zero, add_zero, ← mul_assoc]
  exact recordMass_factor g hw hk (src_supported ((mem_subs.mp hS).1.trans hW))
    (src_supported ((mem_subs.mp hR).1.trans hW))

/-- In each avoiding record the relative weight of the free wire is at
most its unconditional relative weight. -/
theorem parityMass_avoid (hw : w ∈ K) (hk : K ⊆ D) (hW : W ⊆ D \ K) :
    parityMass g D w K W 0 0 * g.Z D 0 ^ 2 ≤
      recordMass g D w K 0 0 * (∑ S ∈ subs W 0, g.Z D (src S)) ^ 2 := by
  have hle : (∑ S ∈ subs W 0, g.Z (D \ K) (src S)) / g.Z (D \ K) 0 ≤
      (∑ S ∈ subs W 0, g.Z D (src S)) / g.Z D 0 := by
    rw [Finset.sum_div, Finset.sum_div]
    exact Finset.sum_le_sum fun _ _ => g.sourceRatio_mono Finset.sdiff_subset _
  have hmul := (div_le_div_iff₀ (g.Z_pos _) (g.Z_pos _)).mp hle
  rw [parityMass_factor g hw hk hW,
    recordMass_factor g hw hk (supportedIn_zero _) (supportedIn_zero _),
    mul_assoc (g.doubleBlock K w 0 0) (g.Z (D \ K) 0), ← sq,
    mul_assoc, mul_assoc (g.doubleBlock K w 0 0), ← mul_pow, ← mul_pow,
    mul_comm (g.Z (D \ K) 0)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (Finset.sum_nonneg fun _ _ => g.Z_nonneg _ _)
      (g.Z_pos _).le) hmul 2) (g.doubleBlock_nonneg _ _ _ _)

/-- Add the same normalized vacuum weight on both sides for a hit.
For a miss the spare vacuum weight pays for the entire even sector. -/
theorem parityMass_record (hw : w ∈ K) (hk : K ⊆ D) (hW : W ⊆ D) :
    recordMass g D w K 0 0 * (if ¬ Disjoint K W then 1 else 0) *
        (∑ S ∈ subs W 0, g.Z D (src S)) ^ 2 +
      parityMass g D w K W 0 0 * g.Z D 0 ^ 2 ≤
    recordMass g D w K 0 0 * (∑ S ∈ subs W 0, g.Z D (src S)) ^ 2 +
      parityMass g D w K W 1 (Current.vertex w) * g.Z D 0 ^ 2 := by
  by_cases hh : Disjoint K W
  · rw [ite_eq_right (not_not.mpr hh), mul_zero, zero_mul, zero_add]
    have hs : W ⊆ D \ K := fun _ hy =>
      Finset.mem_sdiff.mpr ⟨hW hy, Finset.disjoint_right.mp hh hy⟩
    exact le_add_of_le_of_nonneg (parityMass_avoid g hw hk hs)
      (mul_nonneg (parityMass_nonneg _ _ _ _ _ _ _) (sq_nonneg _))
  · rw [ite_eq_left hh, mul_one, parityMass_switch g D w hh]

end Ordinary

open Ordinary

/-- For a component rooted in D only the part of the target in D matters. -/
theorem ordinaryHit_inter (hw : w ∈ D) (W : Finset V) :
    ordinaryHit g D w W = ordinaryHit g D w (W ∩ D) := by
  unfold ordinaryHit
  rw [g.two_root_sum hw 0 0 (fun K => if ¬ Disjoint K W then 1 else 0),
    g.two_root_sum hw 0 0 (fun K => if ¬ Disjoint K (W ∩ D) then 1 else 0)]
  congr 1
  refine Finset.sum_congr rfl fun K hK => ?_
  have hk := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1
  have he : ¬ Disjoint K W ↔ ¬ Disjoint K (W ∩ D) := by
    rw [Finset.not_disjoint_iff, Finset.not_disjoint_iff]
    exact ⟨fun ⟨x,hx,hy⟩ => ⟨x,hx,Finset.mem_inter.mpr ⟨hy,hk hx⟩⟩,
      fun ⟨x,hx,hy⟩ => ⟨x,hx,(Finset.mem_inter.mp hy).1⟩⟩
  simp only [he]

/-- The probability of hitting a target in two vacuum currents is bounded
by the square of the magnetization with the target pinned to plus. -/
theorem ordinaryHit_le_ratio_sq (hw : w ∈ D) (hW : W ⊆ D) :
    ordinaryHit g D w W ≤
      ((∑ S ∈ subs W 1, g.Z D (src S + Current.vertex w)) /
        (∑ S ∈ subs W 0, g.Z D (src S))) ^ 2 := by
  have hs := Finset.sum_le_sum (s := D.powerset.filter fun K => w ∈ K)
    fun K hK => parityMass_record g (Finset.mem_filter.mp hK).2
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1) hW
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_mul, ← Finset.sum_mul, sum_parityMass g hw, sum_parityMass g hw,
    sum_recordMass g hw, ← sq] at hs
  simp only [add_zero] at hs
  unfold ordinaryHit
  rw [div_pow, div_le_div_iff₀ (pow_pos (g.Z_pos _) 2) (pow_pos (ordinaryDen_pos g D W) 2),
    g.two_root_sum hw 0 0 (fun K => if ¬ Disjoint K W then 1 else 0)]
  rw [mul_comm (g.Z D 0 ^ 2), add_comm (b := _ * g.Z D 0 ^ 2)] at hs
  exact le_of_add_le_add_left hs

end IsingI.BoxHit
end
