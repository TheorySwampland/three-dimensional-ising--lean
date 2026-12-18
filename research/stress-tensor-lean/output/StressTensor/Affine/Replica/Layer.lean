module

public import StressTensor.Affine.Replica.Record
public import StressTensor.Affine.Shell.Bound

/-! Use a site-centered shell at all levels except the last one. At
the last level each site in a block is predicted on the same shell.
This gives cancellation under the final projection without changing
any of the preceding conditional centering identities. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Replica

open QFTModel.Ising3D UniqueCFT.Mixing
open UniqueCFT.Transfer (shell mem_shell record)
open UniqueCFT.Entropy (Pattern)
open UniqueCFT.Report.Response (arm arm_pos arm_anti spin_abs)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius latticeRadius_eq_zero)
open IsingI.Harnack (radius_triangle radius_symm)

/-- One common envelope for raw spins, centered shells and the displaced
terminal shell. -/
structure Control (ν : CriticalState) where
  B : ℕ
  C : ℝ
  ζ : ℝ
  two : 2 ≤ B
  pos : 0 < C
  gain : 0 < ζ
  raw : 1 ≤ C * arm ν 1
  center : ∀ o L σ, 0 < L → |Shell.pred ν o L o σ| ≤ C / 2 * arm ν L
  move : ∀ o x L r, 0 < r → B * r ≤ L → latticeRadius (x-o) ≤ r → ∀ σ,
    |Shell.pred ν o L x σ - Shell.pred ν o L o σ| ≤
      C / 2 * ((r : ℝ) / L)^ζ * arm ν L

theorem control_nonempty (ν : CriticalState) : Nonempty (Control ν) := by
  obtain ⟨B, A, ζ, hB, hA, hζ, hc, hm⟩ := Shell.bounds ν
  let C := max (2*A) (arm ν 1)⁻¹
  have hC : A ≤ C/2 := by linarith only [show 2*A ≤ C from le_max_left _ _]
  refine ⟨⟨B, C, ζ, hB, lt_max_of_lt_left (by positivity), hζ, ?_, ?_, ?_⟩⟩
  · exact (inv_mul_cancel₀ (arm_pos ν 1).ne').symm.trans_le
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (arm_pos ν 1).le)
  · exact fun o L σ h => (hc o L σ h).trans (mul_le_mul_of_nonneg_right hC (arm_pos ν L).le)
  · intro o x L r hr hL hx σ
    exact (hm o x L r hr hL hx σ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (by positivity)) (arm_pos ν L).le)

variable {ν : CriticalState} {D : Finset Site} {κ : Type} (π : ↥D → κ)
    {r n k : ℕ}

/-- Choose an occupied site in each nonempty cell. -/
def anchor (i : ↥D) : ↥D :=
  Classical.choose (show ∃ j, π j = π i from ⟨i, rfl⟩)

theorem anchor_label (i : ↥D) : π (anchor π i) = π i :=
  Classical.choose_spec (show ∃ j, π j = π i from ⟨i, rfl⟩)

theorem anchor_eq {i j : ↥D} (he : π i = π j) : anchor π i = anchor π j := by
  unfold anchor
  congr 1
  rw [he]

def center (n k : ℕ) (i : ↥D) : Site := if k = n then (anchor π i).val else i.val

def ambient (n : ℕ) : Finset Site :=
  D ∪ (Finset.range (n+1)).biUnion fun k =>
    Finset.univ.biUnion fun i => shell (center π n k i) (2^k)

theorem ambient_contains (n : ℕ) : D ⊆ ambient π n := Finset.subset_union_left

def layer (ν : CriticalState) (n : ℕ) : ℕ → ↥D → SpinConfiguration → ℝ
  | 0, i => fun σ => spinValue σ i.val
  | k+1, i => Shell.pred ν (center π n k i) (2^k) i.val

def table (ν : CriticalState) (n k : ℕ) (i : ↥D) : Pattern (ambient π n) → ℝ :=
  record (layer π ν n k i)

variable {π}

/-- The spatial diameter hypothesis concerns the original lattice. -/
def Fits (π : ↥D → κ) (r : ℕ) : Prop :=
  ∀ i j, π i = π j → latticeRadius (i.val - j.val) ≤ r

theorem anchor_close (hπ : Fits π r) (i : ↥D) :
    latticeRadius (i.val - (anchor π i).val) ≤ r :=
  hπ i _ (anchor_label π i).symm

theorem layer_local (ν : CriticalState) (hπ : Fits π r) (hr : r < 2^n) (hk : k ≤ n)
    (i : ↥D) : LocalPrediction ν (ambient π n) (2^k) i.val (layer π ν n (k+1) i) := by
  have hc : latticeRadius (i.val - center π n k i) < 2^k := by
    by_cases h : k = n
    · subst k
      simpa only [center, ite_true] using (anchor_close hπ i).trans_lt hr
    rw [center, ite_eq_right h, sub_self, latticeRadius_eq_zero.mpr rfl]
    positivity
  refine ⟨⟨shell (center π n k i) (2^k), ?_, Shell.pred_local ν _ _ _, ?_⟩, ?_⟩
  · intro y hy
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k,
      Finset.mem_range.mpr (Nat.lt_succ_of_le hk),
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hy⟩⟩)
  · intro y hy
    have h := radius_triangle y (center π n k i) i.val
    rw [mem_shell.mp hy, radius_symm (center π n k i) i.val] at h
    omega
  · exact fun _ _ => Shell.pred_outer ν le_rfl hc

theorem previous_local (ν : CriticalState) (hπ : Fits π r) (hr : r < 2^n) (hk : k ≤ n)
    (i : ↥D) : LocalPrediction ν (ambient π n) (2^k) i.val (layer π ν n k i) := by
  cases k with
  | zero =>
    exact (local_spin ν (ambient_contains π n i.property)).mono (Nat.zero_le _)
  | succ k =>
    exact (layer_local ν hπ hr (Nat.le_of_succ_le hk) i).mono
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

end StressTensor.Affine.Replica
end
