module

public import UniqueCFT.Lattice.Cluster.MonotoneComparison
import UniqueCFT.Lattice.Mixing.Flip

/-!
# Terminal correlation under replica agreement

After wiring the two terminal sets separately in each replica, requiring
the replicas to agree on those sets squares the relative orientation
weights. A global flip of the second replica removes the absolute sign.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (g : Graph V E) (D : Finset V) {U W : Finset V} {x y : V}

/-- An unnormalized first-replica test under separate wiring in both
replicas and agreement of the two replicas on the terminal sets. -/
def replicaWiredTest (U W : Finset V) (F : (V → Bool) → ℝ) : ℝ :=
  spinAvg (fun σ => spinAvg (fun τ => g.fieldWeight D 0 1 0 σ * g.fieldWeight D 0 1 0 τ *
    (if fkWired U W σ ∧ fkWired U W τ ∧ (∀ v ∈ U ∪ W, σ v = τ v) then F σ else 0)))

private theorem four_avg_flip (H : (V → Bool) → ℝ) :
    4 * spinAvg H = spinAvg (fun τ => 2 * (H τ + H (fun v => !τ v))) := by
  let flip : (V → Bool) ≃ (V → Bool) :=
    Function.Involutive.toPerm (fun τ v => !(τ v)) (by intro τ; funext v; simp)
  have h : (∑ τ : V → Bool, H (fun v => !τ v)) = ∑ τ, H τ := Equiv.sum_comp flip H
  rw [spinAvg_mul_left, spinAvg, spinAvg, Finset.sum_add_distrib, h]
  ring

omit [Fintype V] in
private theorem wired_agree (hx : x ∈ U) (hy : y ∈ W) {σ τ : V → Bool}
    (hs : fkWired U W σ) (ht : fkWired U W τ) :
    (∀ v ∈ U ∪ W, σ v = τ v) ↔ σ x = τ x ∧ σ y = τ y := by
  constructor
  · intro h
    exact ⟨h _ (Finset.mem_union_left _ hx), h _ (Finset.mem_union_right _ hy)⟩
  · rintro ⟨h₁, h₂⟩ v hv
    rcases Finset.mem_union.mp hv with hu | hw
    · rw [hs.1 v hu x hx, ht.1 v hu x hx, h₁]
    · rw [hs.2 v hw y hy, ht.2 v hw y hy, h₂]

omit [Fintype V] [DecidableEq V] in
private theorem flip_terminal (τ : V → Bool) :
    fkWired U W (fun v => !τ v) ↔ fkWired U W τ := by
  simp [fkWired]

private def wiredDensity (U W : Finset V) (σ : V → Bool) : ℝ :=
  g.fieldWeight D 0 1 0 σ * (if fkWired U W σ then 1 else 0)

private def signedDensity (U W : Finset V) (x y : V) (σ : V → Bool) : ℝ :=
  g.fieldWeight D 0 1 0 σ * (if fkWired U W σ then DSS.sgn (σ x) * DSS.sgn (σ y) else 0)

private theorem terminal_identity (hx : x ∈ U) (hy : y ∈ W)
    (σ τ : V → Bool) (c : ℝ) :
    2 * (g.fieldWeight D 0 1 0 σ * g.fieldWeight D 0 1 0 τ *
      (if fkWired U W σ ∧ fkWired U W τ ∧ (∀ v ∈ U ∪ W, σ v = τ v) then c else 0) +
      g.fieldWeight D 0 1 0 σ * g.fieldWeight D 0 1 0 (fun v => !τ v) *
      (if fkWired U W σ ∧ fkWired U W (fun v => !τ v) ∧ (∀ v ∈ U ∪ W, σ v = !τ v)
        then c else 0)) =
      (wiredDensity g D U W σ * c) * wiredDensity g D U W τ +
        (signedDensity g D U W x y σ * c) * signedDensity g D U W x y τ := by
  have hw : g.fieldWeight D 0 1 0 (fun v => !τ v) = g.fieldWeight D 0 1 0 τ := by
    simp only [fieldWeight, zero_mul, add_zero, DSS.sgn_neg, mul_neg, neg_mul, neg_neg]
  rw [hw, flip_terminal]
  unfold wiredDensity signedDensity
  by_cases hs : fkWired U W σ
  · by_cases ht : fkWired U W τ
    · have he := wired_agree hx hy hs ((flip_terminal τ).mpr ht)
      simp only [hs, ht, true_and, wired_agree hx hy hs ht, he, ↓reduceIte]
      cases σ x <;> cases σ y <;> cases τ x <;> cases τ y <;> simp [DSS.sgn] <;> ring
    · simp [ht]
  · simp [hs]

private theorem avg_add (H K : (V → Bool) → ℝ) :
    spinAvg (fun σ => H σ + K σ) = spinAvg H + spinAvg K := by
  rw [spinAvg, spinAvg, spinAvg, Finset.sum_add_distrib, add_div]

private theorem four_replicaWiredTest (hx : x ∈ U) (hy : y ∈ W)
    (F : (V → Bool) → ℝ) :
    4 * replicaWiredTest g D U W F =
      spinAvg (fun σ => wiredDensity g D U W σ * F σ) * spinAvg (wiredDensity g D U W) +
      spinAvg (fun σ => signedDensity g D U W x y σ * F σ) *
        spinAvg (signedDensity g D U W x y) := by
  unfold replicaWiredTest
  rw [← spinAvg_mul_left, ← spinAvg_mul_right, ← spinAvg_mul_right, ← avg_add]
  refine congrArg spinAvg (funext fun σ => ?_)
  rw [four_avg_flip, ← spinAvg_mul_left, ← spinAvg_mul_left, ← avg_add]
  exact congrArg spinAvg (funext fun τ => terminal_identity g D hx hy σ τ (F σ))

private theorem replicaWiredTest_one (hx : x ∈ U) (hy : y ∈ W) :
    4 * replicaWiredTest g D U W (fun _ => 1) =
      (fkWiredZ g D (fkWired U W)) ^ 2 + spinAvg (signedDensity g D U W x y) ^ 2 := by
  rw [four_replicaWiredTest g D hx hy]
  simp only [mul_one, sq]
  rfl

private theorem replicaWiredTest_pair (hx : x ∈ U) (hy : y ∈ W) :
    4 * replicaWiredTest g D U W (fun σ => DSS.sgn (σ x) * DSS.sgn (σ y)) =
      2 * spinAvg (signedDensity g D U W x y) * fkWiredZ g D (fkWired U W) := by
  have h₁ (σ : V → Bool) :
      wiredDensity g D U W σ * (DSS.sgn (σ x) * DSS.sgn (σ y)) =
        signedDensity g D U W x y σ := by
    by_cases h : fkWired U W σ <;> simp [wiredDensity, signedDensity, h]
  have h₂ (σ : V → Bool) :
      signedDensity g D U W x y σ * (DSS.sgn (σ x) * DSS.sgn (σ y)) =
        wiredDensity g D U W σ := by
    rw [← h₁, mul_assoc, mul_mul_mul_comm (DSS.sgn _), DSS.sgn_sq, DSS.sgn_sq, one_mul, mul_one]
  rw [four_replicaWiredTest g D hx hy]
  simp only [h₁, h₂]
  change _ = 2 * _ * spinAvg (wiredDensity g D U W)
  ring

theorem replicaWiredTest_pos (hx : x ∈ U) (hy : y ∈ W) :
    0 < replicaWiredTest g D U W (fun _ => 1) := by
  have h := replicaWiredTest_one g D hx hy
  have hz := fkWiredZ_pos g D (fkWired_nonempty U W)
  linarith only [h, sq_pos_of_pos hz, sq_nonneg (spinAvg (signedDensity g D U W x y))]

/-- The common terminal pair has correlation 2d/(1+d²), where d is
the one-replica wired correlation. -/
theorem replicaWiredPair [DecidableEq E] (hx : x ∈ U) (hy : y ∈ W) :
    replicaWiredTest g D U W (fun σ => DSS.sgn (σ x) * DSS.sgn (σ y)) /
      replicaWiredTest g D U W (fun _ => 1) =
      2 * fkWiredConnection g D U W / (1 + fkWiredConnection g D U W ^ 2) := by
  rw [← mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0),
    replicaWiredTest_pair g D hx hy, replicaWiredTest_one g D hx hy,
    fkWiredConnection_eq_wiredPair g D hx hy]
  have hz := fkWiredZ_pos g D (fkWired_nonempty U W)
  unfold signedDensity
  field_simp

end UniqueCFT.Mixing

end
