module

public import UniqueCFT.Entropy.Planar.Matrix.Copies
public import UniqueCFT.Entropy.Planar.Diagonal.Approx

/-! Exact column recovery by unital finite matrix systems. Both the
operators and their adjoints agree on the growing leading block.
The bounded strong-star density theorem then applies to all words. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.CountableMatrix

open Filter PulseWord.Algebra
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S F : VonNeumannAlgebra H} (d : CountableMatrix S)

def Matches (n : ℕ) (a b : Op H) : Prop :=
  ‖b‖ ≤ 1 ∧ ∀ i : Fin n,
    b * d.e i i = a * d.e i i ∧ star b * d.e i i = star a * d.e i i

structure Resolves (n : ℕ) (F : VonNeumannAlgebra H) : Prop where
  matrix : ∀ i j : Fin n, ∃ b ∈ F, d.Matches n (d.e i j) b
  binary : ∀ l < n, ∃ b ∈ F, d.Matches n (d.p l) b

variable {d} {n : ℕ}

theorem Atoms.resolves {B : Type} [Fintype B] [Nonempty B] [DecidableEq B] [NeZero n]
    (u : d.Atoms B) (h : ∀ l < n, u.Reads l)
    (he : ∀ i j : B × Fin n, u.entry i j ∈ F) : d.Resolves n F := by
  constructor
  · intro i j
    refine ⟨u.copy i j, sum_mem (fun b _ => he _ _), u.copy_norm i j, fun t =>
      ⟨u.copy_column i j t, ?_⟩⟩
    rw [u.copy_star, d.star_unit]
    exact u.copy_column j i t
  · intro l hl
    obtain ⟨f, hf⟩ := h l hl
    refine ⟨u.mask n f, sum_mem (fun _ _ => sum_mem fun _ _ => he _ _),
      (u.mask_proj n f).norm_le, fun t => ⟨u.mask_column hf t, ?_⟩⟩
    rw [(u.mask_proj n f).isSelfAdjoint.star_eq, (d.proj l).isSelfAdjoint.star_eq]
    exact u.mask_column hf t

variable {T : ℕ → VonNeumannAlgebra H}

theorem approx_of_matches (d : CountableMatrix S) {a : Op H}
    (ha : ∀ᶠ n in atTop, ∃ b ∈ T n, d.Matches (n+1) a b) :
    Approx T a := by
  classical
  let good := fun n => ∃ b ∈ T n, d.Matches (n+1) a b
  let f := fun n => if h : good n then h.choose else 0
  have hm (n : ℕ) : f n ∈ T n ∧ ‖f n‖ ≤ 1 ∧ (good n → d.Matches (n+1) a (f n)) := by
    unfold f
    split
    · next h => exact ⟨h.choose_spec.1, h.choose_spec.2.1, fun _ => h.choose_spec.2⟩
    · next h => exact ⟨zero_mem _, by simp, fun e => (h e).elim⟩
  have hc (i : ℕ) : ∀ᶠ n in atTop,
      f n * d.e i i = a * d.e i i ∧ star (f n) * d.e i i = star a * d.e i i := by
    filter_upwards [ha, eventually_ge_atTop i] with n hn hi
    exact ((hm n).2.2 hn).2 ⟨i, Nat.lt_succ_of_le hi⟩
  have hn (n) := (hm n).2.1
  have hs (n) : ‖star (f n)‖ ≤ 1 :=
    (ContinuousLinearMap.adjoint.norm_map (f n)).le.trans (hn n)
  refine ⟨f, 1, fun n => (hm n).1, hn, fun x => ⟨?_, ?_⟩⟩
  · exact d.toCountableUnits.strong_of_columns hn (fun i => (hc i).mono fun _ h => h.1) x
  · exact d.toCountableUnits.strong_of_columns (f := fun n => star (f n)) hs
      (fun i => (hc i).mono fun _ h => h.2) x

theorem generated_of_resolves (d : CountableMatrix S) (h : ∀ n, d.Resolves (n+1) (T n)) :
    Generated T S := by
  have he (i j : ℕ) : Approx T (d.e i j) := by
    apply d.approx_of_matches
    filter_upwards [eventually_ge_atTop i, eventually_ge_atTop j] with n hi hj
    exact (h n).matrix ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩
  have hp (k : ℕ) : Approx T (d.p k) := by
    apply d.approx_of_matches
    filter_upwards [eventually_ge_atTop k] with n hk
    exact (h n).binary k (Nat.lt_succ_of_le hk)
  intro x hx a ha
  have hc := d.generated a (fun i j => ha _ (he i j)) (fun k => ha _ (hp k))
  exact (VonNeumannAlgebra.mem_commutant_iff.mp hc x hx).symm

theorem approximable_of_resolves [TopologicalSpace.SeparableSpace H]
    (d : CountableMatrix S) (h : ∀ n, ∃ F : VonNeumannAlgebra H,
      F ≤ S ∧ Factor F ∧ d.Resolves (n+1) F) : Approximable S := by
  choose T hs hf hr using h
  exact ⟨T, hf, hs, (d.generated_of_resolves hr).approx⟩

end UniqueCFT.Entropy.Planar.CountableMatrix
end
