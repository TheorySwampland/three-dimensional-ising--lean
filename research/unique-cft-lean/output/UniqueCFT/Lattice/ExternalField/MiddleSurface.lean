module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

/-!
# Choosing intermediate surfaces

The integer interval from `r + 2*d` to `r + 5*d/2` contains the required
number of surfaces at spacing `2*s`. The estimate is uniform in the
rounding of the scale ratio.
-/

@[expose] public section
namespace UniqueCFT.Mixing

/-- Choose a positive fraction of the scale ratio many surfaces, with
strict gaps larger than the patch radius. -/
theorem exists_middle_surfaces {r R d s K k : ℕ} (hk : 0 < k) (hs : 0 < s)
    (hd : s ≤ d) (hr : r + 4 * d ≤ R) (hR : R ≤ k * d)
    (hK : R ≤ K * s) (hK' : K * s ≤ 2 * R) :
    ∃ I : Finset ℕ, (1 / (8 * (k : ℝ))) * K ≤ I.card ∧ I.card ≤ K ∧
      (∀ t ∈ I, r + 2 * d ≤ t) ∧ (∀ t ∈ I, 2 * t ≤ 2 * r + 5 * d) ∧
      (∀ t ∈ I, ∀ u ∈ I, t < u → t + s < u) := by
  let n := d / (4 * s)
  let f := fun i : ℕ => r + 2 * d + i * (2 * s)
  have hs' : 0 < 2 * s := by omega
  have hmono : StrictMono f := by
    intro i j hij
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hij hs') _
  have he : n * (4 * s) ≤ d := Nat.div_mul_le_self _ _
  have he' : d ≤ (n + 1) * (4 * s) := by
    rw [Nat.mul_comm]
    exact (Nat.lt_mul_div_succ d (by omega : 0 < 4 * s)).le
  have hcard : ((Finset.range (n + 1)).image f).card = n + 1 := by
    rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_range]
  refine ⟨(Finset.range (n + 1)).image f, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard, one_div, inv_mul_le_iff₀ (by positivity)]
    have hlu : K ≤ 8 * k * (n + 1) := by
      apply Nat.le_of_mul_le_mul_right _ hs
      calc
        _ ≤ 2 * R := hK'
        _ ≤ 2 * (k * ((n + 1) * (4 * s))) :=
          Nat.mul_le_mul_left _ (hR.trans (Nat.mul_le_mul_left _ he'))
        _ = _ := by ring
    exact_mod_cast hlu
  · rw [hcard]
    apply Nat.le_of_mul_le_mul_right _ hs
    rw [Nat.add_mul, one_mul]
    rw [← Nat.mul_assoc, Nat.mul_comm n, Nat.mul_assoc] at he
    omega
  · intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact Nat.le_add_right _ _
  · intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    have hi' := (Nat.mul_le_mul_right (4 * s)
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans he
    rw [show i * (4 * s) = 2 * (i * (2 * s)) by ring] at hi'
    unfold f
    omega
  · intro t ht u hu htu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    have hstep := Nat.mul_le_mul_right (2 * s)
      (show i + 1 ≤ j from hmono.lt_iff_lt.mp htu)
    rw [Nat.add_mul, one_mul] at hstep
    unfold f
    omega

end UniqueCFT.Mixing
