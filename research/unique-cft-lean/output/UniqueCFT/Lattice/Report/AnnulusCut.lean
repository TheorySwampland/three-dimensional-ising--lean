module

public import UniqueCFT.Lattice.Report.AnnulusGap
import IsingI.Harnack.Cut
import Mathlib.Tactic.Linarith

/-! A common separating surface and a common density bound in both
orientations. The distant endpoint may be an arbitrary finite set.
In particular the constant is independent of the outer host size. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Annulus

open Filter QFTModel.Ising3D
open Entropy.Transfer (pair Separates)
open Mixing (CrossRatioBound)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical Topology

variable {r R a : ℝ} {i : Site}

theorem zone_outer (h : i ∈ zone r R a) : radius r a < latticeRadius i :=
  lt_of_not_ge fun hx => (Finset.mem_sdiff.mp h).2 (mem_core.mpr hx)

theorem exists_cut (ν : CriticalState) (hr : 0 < r) (hs : r < R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ H : Finset Site,
      (∀ i ∈ H, radius r a ≤ latticeRadius i ∧ latticeRadius i ≤ radius R a) ∧
      ∀ (A B : Finset Site), A ⊆ core r a → (∀ j ∈ B, radius R a ≤ latticeRadius j) →
        Separates ν.val A H B ∧ CrossRatioBound (pair ν.val H B) C ∧
          CrossRatioBound (pair ν.val H A) C ∧ CrossRatioBound (pair ν.val A B) C := by
  let d := (R-r)/10
  let m := (r+R)/2
  have hd : 0 < d := by unfold d; linarith
  have hm : 0 < m := by unfold m; linarith
  obtain ⟨k, hk, hratio⟩ := exists_ratio hm hd
  obtain ⟨b, C, hb, hC, h⟩ := Transfer.exists_pair_odds ν k hk
  refine ⟨C, hC, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hratio, (radius_diverges hd).eventually (eventually_ge_atTop b),
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hd)] with a ha hk' hbig hsmall
  change 0 < a at ha
  have hi := radius_room ha hr hd (R := m) (by unfold d m; linarith) hsmall
  have ho := radius_room ha hm hd (R := R) (by unfold d m; linarith) hsmall
  let H := Transfer.shell 0 (radius m a)
  have he (i : Site) (hi : i ∈ H) : latticeRadius i = radius m a := by
    simpa only [sub_zero] using Transfer.mem_shell.mp hi
  have hl (i : Site) (hi : i ∈ H) : latticeRadius (i - 0) ≤ k * radius d a :=
    (Transfer.mem_shell.mp hi).le.trans hk'
  refine ⟨H, fun i h₁ => by rw [he i h₁]; omega, ?_⟩
  intro A B hA hB
  have hin (j : Site) (hj : j ∈ A) : latticeRadius j ≤ radius r a := mem_core.mp (hA hj)
  have hsep : Separates ν.val A H B := Transfer.separates_shell ν
    (fun i h₁ => by rw [sub_zero]; have := hin i h₁; omega)
    (fun j h₁ => by rw [sub_zero]; have := hB j h₁; omega)
  have hb' : CrossRatioBound (pair ν.val H B) C := by
    apply h 0 (radius d a) hbig _ _ hl
    intro i hi' j hj
    have ht := IsingI.Harnack.radius_triangle j i 0
    rw [sub_zero, sub_zero, he i hi'] at ht
    have := hB j hj
    omega
  have ha' : CrossRatioBound (pair ν.val H A) C := by
    apply h 0 (radius d a) hbig _ _ hl
    intro i hi' j hj
    have ht := IsingI.Harnack.radius_triangle i j 0
    rw [sub_zero, sub_zero, he i hi', IsingI.Harnack.radius_symm i j] at ht
    have := hin j hj
    omega
  exact ⟨hsep, hb', ha', hsep.markov.odds (Entropy.Transfer.pair_nonneg ν.val)
    (Entropy.Transfer.pair_nonneg ν.val) hb'⟩

/-- The direct bound on the microscopic spin kernel, independent of
the particular records used inside and outside the two cubes. -/
theorem exists_bound (ν : CriticalState) (hr : 0 < r) (hs : r < R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ),
      ∀ (A B : Finset Site), A ⊆ core r a → (∀ j ∈ B, radius R a ≤ latticeRadius j) →
        ∀ z, |kernel ν A B z| ≤ C := by
  obtain ⟨C, hc, h⟩ := exists_cut ν hr hs
  refine ⟨C, hc, ?_⟩
  filter_upwards [h] with a ha A B hA hB
  obtain ⟨_, _, he⟩ := ha
  exact kernel_le_of_odds ν (he A B hA hB).2.2.2

end UniqueCFT.Report.Annulus
end
