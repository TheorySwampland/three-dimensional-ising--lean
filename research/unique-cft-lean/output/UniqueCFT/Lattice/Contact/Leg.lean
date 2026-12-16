module

public import UniqueCFT.Lattice.Contact.Definition
public import UniqueCFT.Lattice.Contact.Neighbor
public import UniqueCFT.Lattice.Contact.Separator
public import UniqueCFT.Lattice.Contact.Scale
public import UniqueCFT.Lattice.Contact.Cut
import IsingI.Interior
import IsingI.WireBound.Estimate

/-! A positive source in a lattice cube inside an arbitrary ferromagnet.
Only the original correlations of that same network enter on the right.
The ambient graph may carry additional layers and arbitrary wiring. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid DSS
open IsingI BoxHit Harnack

universe u

private theorem sphere_lower {V : Type*} [Fintype V] {J : V → V → ℝ}
    {a : Site → V} {o : Site} {d L R : ℕ} {ν : CriticalState} {c : ℝ}
    (hJ : ∀ i j, 0 ≤ J i j) (H : Intact J a o R)
    (hd : 0 < d) (hdR : d ≤ R) (hL : L * d ≤ R)
    (hc : 0 < c) (hi : InteriorLower ν L c)
    (i j : Site) (hi' : latticeRadius (i - o) = d) (hj' : latticeRadius (j - o) = d) :
    16 * (WireBound.threshold c * Real.sqrt (density ν d)) ^ 2 ≤
      correlation J 0 (a i) (a j) := by
  rw [WireBound.threshold_eq ν hc hd]
  apply le_trans _ (H.lower hJ (hi'.le.trans hdR) (hj'.le.trans hdR))
  have ht := radius_triangle j o i
  rw [radius_symm o i] at ht
  exact hi _ o d hd (WireBound.cube_mono _ hL) i (mem_cube.mpr (by omega))
    j (mem_cube.mpr (by omega)) d hd (by omega)

/-- Uniform over all external networks and all strengths of the source. -/
theorem exists_leg_bound (ν : CriticalState) :
    ∃ (K : ℕ) (C : ℝ), 1 ≤ K ∧ 0 < C ∧ LegBound.{u} ν K C := by
  obtain ⟨b, A, hb, hA, hleg⟩ := Wiring.exists_single ν
  obtain ⟨C, hC, harm⟩ := Wiring.exists_mean_bound ν
  obtain ⟨L, c, hL, hc, hi⟩ := interior_lower ν
  have hε := WireBound.threshold_pos hc
  obtain ⟨m, k, hm, hk, hsmall⟩ :=
    exists_small_shell ν b L hb (by omega) hA hC hε
  have hm' : 1 ≤ m := hb.trans hm
  have hk' : 1 ≤ k := by omega
  refine ⟨(k + 1) * m, (m : ℝ)^2 / WireBound.threshold c, Nat.mul_pos (by omega) hm',
    by positivity, ?_⟩
  intro V _ J hJ a o s x hs H hx h hh hsrc M hM hmax
  rw [Nat.mul_assoc] at H hx hmax
  let d := m * s
  let R := (k + 1) * d
  have hd : 0 < d := Nat.mul_pos hm' hs
  have hsd : s ≤ d := Nat.le_mul_of_pos_left _ hm'
  have hbd : b * s ≤ d := Nat.mul_le_mul_right _ hm
  have hk₀ : 0 < k * d := Nat.mul_pos hk' hd
  have hdR : d < R := by simp only [R, Nat.add_mul, Nat.one_mul]; omega
  have hL' : L * d ≤ R := Nat.mul_le_mul_right _ (by omega)
  have hu := mul_pos hε (Real.sqrt_pos.mpr (density_pos ν hd))
  have hshell (i : Site) (hi' : latticeRadius (i - o) = d) :
      mean J h (a i) ≤ WireBound.threshold c * Real.sqrt (density ν d) := by
    refine (shell_mean_upper hJ hA hleg harm hs hsd hbd hdR H hh hsrc hi').trans ?_
    rw [show R - d = k * d by simp [R, Nat.add_mul]]
    exact hsmall s hs
  refine change_leg_scale hs hm' hε (mean_nonneg J hJ h hh x) ?_
  exact split_mean hJ (H.shrink hdR.le) (hx.shrink hdR.le) hh (hsrc.mono hsd) hu hM
    (sphere_lower hJ H hd hdR.le hL' hc hi) hshell
    (fun i hi' => hmax i (hi'.le.trans hdR.le))

end UniqueCFT.Contact
end
