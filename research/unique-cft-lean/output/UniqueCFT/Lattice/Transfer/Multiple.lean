module

public import UniqueCFT.Lattice.Transfer.Slot
public import UniqueCFT.Lattice.Mirror.Translate
import Mathlib.Tactic.Ring

/-!
# Simultaneous replacement of finitely many inner blocks

The averaging kernels come from the original vacuum separately for each
slot. At every step the remaining test may depend jointly on all other
records. A common conditional-independence theorem for all reports at once
is unnecessary.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory Entropy Entropy.Transfer Mixing QFTModel.Ising3D

variable {P E : Type*} {d : E → E → ℝ} {ν : CriticalState}
    {A H B : Finset Site} {C ε : ℝ}
    {a : SpinConfiguration → P} {s : SpinConfiguration → E}
    {R : Averaging P E d}

/-- A single bounded replacement with a second gap outside the separating
surface. The inner record A may include the sites used by the signal. -/
structure Screen (ν : CriticalState) (A H B : Finset Site) {d : E → E → ℝ}
    (R : Averaging P E d) (a : SpinConfiguration → P) (s : SpinConfiguration → E)
    (C ε : ℝ) : Prop where
  label : Reads A a
  signal : Reads A s
  cut : Separates ν.val A H B
  positive : 0 < C
  odds : CrossRatioBound (pair ν.val H B) C
  error : ∀ f : P → ℝ, (∀ p, |f p| ≤ 1) → ∀ g : Pattern H → ℝ, (∀ h, |g h| ≤ 1) →
    |∫ σ, (f (a σ) - R.value (s σ) f) * g (readPattern H σ) ∂ν.val.toMeasure| ≤ ε

theorem Screen.replace (hs : Screen ν A H B R a s C ε)
    {F : SpinConfiguration → P → ℝ} (hF : Reads B F) (hf : ∀ τ p, |F τ p| ≤ 1)
    {G : SpinConfiguration → ℝ} (hG : SpinLocal B G) (hg : ∀ τ, |G τ| ≤ 1) :
    |∫ σ, G σ * (F σ (a σ) - R.value (s σ) (F σ)) ∂ν.val.toMeasure| ≤ C * ε := by
  refine joint_replacement hs.cut hs.positive hs.odds
    (fun τ σ => G τ * (F τ (a σ) - R.value (s σ) (F τ))) ?_ ?_ ?_
  · intro τ x y hxy
    dsimp only
    rw [hs.label _ _ hxy, hs.signal _ _ hxy]
  · intro σ x y hxy
    dsimp only
    rw [hG _ _ hxy, hF _ _ hxy]
  intro τ g hb
  simp only [mul_assoc (G τ)]
  rw [integral_const_mul, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hg τ)).trans (hs.error _ (hf τ) g hb)

section Family

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {P E : ι → Type*}
    {d : ∀ i, E i → E i → ℝ}
    {A H B : ι → Finset Site} {C ε : ι → ℝ}
    {a : SpinConfiguration → Label P} {s : SpinConfiguration → Label E}
    {R : ∀ i, Averaging (P i) (E i) (d i)}
    {F : Label P → ℝ} {G : SpinConfiguration → ℝ}

theorem replace_local
    (h : ∀ i, Screen ν (A i) (H i) (B i) (R i) (fun σ => a σ i) (fun σ => s σ i) (C i) (ε i))
    (F : Label P → ℝ) (l : List ι) :
    SpinLocal (Finset.univ.biUnion A)
      (fun σ => Averaging.replace R F l (s σ) (a σ)) := by
  intro σ τ he
  have hh (i : ι) (j : Site) (hj : j ∈ A i) : σ j = τ j :=
    he j (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩)
  exact Averaging.replace_congr R l (fun i _ => (h i).signal σ τ (hh i))
    (fun i _ => (h i).label σ τ (hh i))

omit [Fintype ι] in
theorem replace_step
    (h : ∀ i, Screen ν (A i) (H i) (B i) (R i) (fun σ => a σ i) (fun σ => s σ i) (C i) (ε i))
    (ho : ∀ i j, j ≠ i → A j ⊆ B i)
    (hf : ∀ x, |F x| ≤ 1) (hG : ∀ i, SpinLocal (B i) G) (hg : ∀ τ, |G τ| ≤ 1)
    (i : ι) (l : List ι) (hi : i ∉ l) :
    |∫ σ, G σ * (Averaging.replace R F l (s σ) (a σ) -
      Averaging.replace R F (i :: l) (s σ) (a σ)) ∂ν.val.toMeasure| ≤ C i * ε i := by
  let U (τ : SpinConfiguration) (p : P i) :=
    Averaging.replace R F l (s τ) (Function.update (a τ) i p)
  have hu : Reads (B i) U := by
    intro τ τ' hτ
    exact Averaging.before_congr R hi (fun j hj => ((h j).signal.mono (ho i j hj)) τ τ' hτ)
      (fun j hj => ((h j).label.mono (ho i j hj)) τ τ' hτ)
  have he := (h i).replace hu (fun τ p => Averaging.replace_bound R hf _ _ _) (hG i) hg
  simp only [U, Function.update_eq_self] at he
  exact he

/-- Each report is charged once. Products of errors or factors depending
on the dimension of the full observation table do not occur. -/
theorem replace_all
    (h : ∀ i, Screen ν (A i) (H i) (B i) (R i) (fun σ => a σ i) (fun σ => s σ i) (C i) (ε i))
    (ho : ∀ i j, j ≠ i → A j ⊆ B i)
    (hf : ∀ x, |F x| ≤ 1) (hG : ∀ i, SpinLocal (B i) G) (hg : ∀ τ, |G τ| ≤ 1)
    (l : List ι) (hl : l.Nodup) :
    |(∫ σ, G σ * F (a σ) ∂ν.val.toMeasure) -
      ∫ σ, G σ * Averaging.replace R F l (s σ) (a σ) ∂ν.val.toMeasure| ≤
        (l.map (fun i => C i * ε i)).sum := by
  induction l with
  | nil => simp [Averaging.replace]
  | cons i l ih =>
    have hd := List.nodup_cons.mp hl
    have hi := replace_step h ho hf hG hg i l hd.1
    simp only [mul_sub] at hi
    rw [integral_sub (((hG i).product (replace_local h F l)).integrable ν.val)
      (((hG i).product (replace_local h F (i :: l))).integrable ν.val)] at hi
    rw [List.map_cons, List.sum_cons, add_comm (C i * ε i)]
    exact (abs_sub_le _ _ _).trans (add_le_add (ih hd.2) hi)

end Family
end UniqueCFT.Transfer
end
