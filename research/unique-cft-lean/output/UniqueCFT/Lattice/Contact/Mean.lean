module

public import UniqueCFT.Lattice.Contact.Leg
public import UniqueCFT.Lattice.Contact.Mirror
public import UniqueCFT.Lattice.Contact.Pin
public import UniqueCFT.Lattice.Contact.Step
import IsingI.Interior
import IsingI.Barrier.GKS

/-! Transfer of a one-spin reflection estimate to a volume comparison
on the even sublattice. No regularity of the exterior graph is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid DSS
open IsingI BoxHit Harnack
open UniqueCFT.Mixing

universe u
variable {V : Type u} {J : V → V → ℝ} {a : Site → V} {o : Site}
    {x : V} {s t t₀ K : ℕ} {ν : CriticalState} {A C : ℝ}

theorem supported_shell (H : Intact J a o t) (v : ℝ) :
    Supported a o t (pinField ((shell t).map H.patch.vertex) v) := by
  intro x hx
  apply ite_eq_right
  intro hx'
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hx'
  exact hx _ (offset_mem o i) hi

/-- Conditional independence cancels one factor of the local density:
the mirror estimate and the positive leg use precisely opposite powers. -/
theorem step_of_mirror [Fintype V] (hJ : ∀ i j, 0 ≤ J i j)
    (hK : 1 ≤ K) (hleg : LegBound.{u} ν K C)
    (hod : ∀ t : ℕ, t₀ ≤ t → 0 < t → Mirror.SingleBoundary ν A t)
    (H : Intact J a o (4 * s)) (hx : Outside a o (4 * s) x) :
    StepBound (fun y => correlation J 0 x (a y)) o s K t₀ (C * A) := by
  intro w hw t ht₀ ht hroom M hM hmax i
  have htK := Nat.le_mul_of_pos_left t hK
  have hw' : latticeRadius (w - o) + K * t ≤ 4 * s := by omega
  have H' := H.subcube hw'
  have hx' := hx.subcube hw'
  let Z := C / Real.sqrt (density ν t) * M
  let P := H'.shrink htK
  have hm (η) : |P.patch.pinned η (fun σ => sgn (σ x))| ≤ Z * P.patch.pinned η (fun _ => 1) :=
    P.patch.pinned_mean_bound hJ x (fun v hv =>
      hleg J hJ a w t x ht H' hx' _ (pinField_nonneg _ hv.le)
        (supported_shell P v) _ hM hmax) η
  refine (mirror_step ht (hod t ht₀ ht) P (hx'.shrink htK) hm i).trans_eq ?_
  have hg := Real.sqrt_pos.mpr (density_pos ν ht)
  unfold Z
  field_simp

/-- Local mean value bound for an unperturbed two-point leg on an
intact cube, from a uniform centered-difference estimate. -/
theorem mean_bound_of_mirror (ν : CriticalState) {A : ℝ} (hA : 0 < A)
    (hod : ∀ t : ℕ, t₀ ≤ t → 0 < t → Mirror.SingleBoundary ν A t) :
    ∃ K D : ℕ, ∃ C : ℝ, 1 ≤ D ∧ 4 * D ≤ K ∧ 0 < C ∧ MeanBound.{u} ν K D C := by
  obtain ⟨D, C, hD, hC, hleg⟩ := exists_leg_bound.{u} ν
  obtain ⟨L, c, hL, hc, hi⟩ := interior_lower ν
  let R := D * (t₀ + ⌈48 * (C * A)⌉₊ + 1) + 3
  let B := (c * density ν 1)⁻¹
  let X := (2 * (R : ℝ))^3 * (2 * B)
  have hR : 2 ≤ R := by unfold R; omega
  have hB : 0 < B := inv_pos.mpr (mul_pos hc (density_pos ν (by decide)))
  have hX : 0 < X := by
    unfold X
    have : 0 < R := by omega
    positivity
  have hK : 4 * D ≤ (L + 4) * D := Nat.mul_le_mul_right _ (by omega)
  refine ⟨(L + 4) * D, D, C * X, hD, hK, mul_pos hC hX, ?_⟩
  intro V _ J hJ a o s x hs H hx h hh hsrc
  let f (i : Site) := correlation J 0 x (a i)
  have hf (i) : 0 ≤ f i := Barrier.correlation_nonneg hJ _ _
  have hd : 0 < D * s := Nat.mul_pos hD hs
  have hds := Nat.le_mul_of_pos_left s hD
  rw [Nat.mul_assoc] at H hx
  have h₁ := Nat.mul_le_mul_right (D * s) (show 4 ≤ L + 4 by omega)
  have h₂ := Nat.mul_le_mul_right (D * s) (show L + 2 ≤ L + 4 by omega)
  have hstep := step_of_mirror hJ hD hleg hod (H.shrink h₁) (hx.shrink h₁)
  have hp : PeakPersistence f o (D * s) R := hstep.exists_persistence hf (mul_pos hC hA).le
  have hn : NeighborComparison f o (D * s) B :=
    neighbor_comparison hJ hc (by omega) hi (H.shrink h₂) hd x
  let T := ∑ i ∈ evenCube o (3 * (D * s)), f i
  have hT : 0 ≤ T := Finset.sum_nonneg (fun i _ => hf i)
  have hsR : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hmax (y) (hy : latticeRadius (y - o) ≤ D * s) : f y ≤ X * T / (s : ℝ)^3 := by
    rw [le_div_iff₀ (pow_pos hsR 3), mul_comm]
    apply le_trans _ (volume_bound hd hR hB.le hf hp hn hy)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hsR.le (Nat.cast_le.mpr hds) _) (hf y)
  have hr := Nat.le_mul_of_pos_left (D * s) (show 0 < L + 4 by omega)
  refine (hleg J hJ a o s x hs (H.shrink hr) (hx.shrink hr) h hh hsrc _
    (by positivity) hmax).trans_eq ?_
  change _ = C * X / volumeScale ν s * T
  unfold volumeScale
  ring

end UniqueCFT.Contact
end
