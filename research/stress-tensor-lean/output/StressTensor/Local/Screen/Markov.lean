module

public import StressTensor.Local.Screen.Condition
public import StressTensor.Affine.Locality.Posterior

/-! An exact transfer of posterior changes to a separating surface.
The reports may share an arbitrary nonzero field all the way to the
surface. The same identity holds on either side of the surface. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Screen

open QFTModel.Ising3D UniqueCFT.Mixing UniqueCFT.Entropy
open UniqueCFT.Transfer (Boundary shell mem_shell shell_boundary)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open StressTensor.Affine.Locality

variable (ν : CriticalState) {D I T : Finset Site} {b c : Site → ℝ}
    {y z : Affine.Space D} {F : SpinConfiguration → ℝ}

/-- Only the field on the test side needs to agree. The perturbation is
read on the separating record, without moving the spin observable itself. -/
theorem boundary_delta {U : Set Site} {W : Finset Site} (h : Boundary U W)
    (hW : ∀ i ∈ W, i ∉ U) (hI : ∀ i ∈ I, i ∈ U) (hT : ∀ i ∈ T, i ∉ U)
    (hc : DiffersOn T b c y z) (hF : SpinLocal I F) :
    expect ν D c z F - expect ν D b y F =
      expect ν D b y (fun σ => delta ν D b c W y z (readPattern W σ) * F σ) := by
  classical
  let A := I ∪ D.filter (· ∈ U)
  let B := W ∪ D.filter (· ∉ U)
  have ha : ∀ i ∈ A, i ∈ U := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact hI _ hi
    · exact (Finset.mem_filter.mp hi).2
  have hb : ∀ i ∈ B, i ∉ U := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact hW _ hi
    · exact (Finset.mem_filter.mp hi).2
  let a : Site → ℝ := fun i => if i ∈ U then b i else 0
  have hs : SpinLocal A (likelihood D a y) := by
    intro σ τ e
    have he : Affine.rawSignal D a σ = Affine.rawSignal D a τ := by
      ext i
      by_cases hi : i.val ∈ U
      · have hx := e i.val (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨i.property, hi⟩))
        simp only [Affine.rawSignal, WithLp.ofLp_toLp, spinValue, hx]
      · simp [Affine.rawSignal, a, hi]
    unfold likelihood
    rw [he]
  have hu (i : ↥D) (hi : i.val ∉ B) : i.val ∈ U :=
    by_contra fun hn => hi (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨i.property, hn⟩))
  have h₁ : DiffersOn B a b y y := by
    intro i hi
    rw [show a i.val = b i.val from ite_eq_left (hu i hi)]
  have h₂ : DiffersOn B a c y z := by
    intro i hi
    exact (h₁ i hi).trans (hc i (fun ht => hT _ ht (hu i hi)))
  refine delta_of_factor ν (h.separates ν ha hb) Finset.subset_union_left
    (hF.mono Finset.subset_union_left) hs likelihood_pos h₁.ratio_local ?_ h₂.ratio_local ?_
  · intro σ
    rw [mul_comm, ratio_weight]
  · intro σ
    rw [mul_comm, ratio_weight]

/-- Exterior data change, with a common interior report. -/
theorem inner_delta (o : Site) (r : ℕ)
    (hI : ∀ i ∈ I, latticeRadius (i - o) < r) (hT : ∀ i ∈ T, r ≤ latticeRadius (i - o))
    (hc : DiffersOn T b c y z) (hF : SpinLocal I F) :
    expect ν D c z F - expect ν D b y F =
      expect ν D b y (fun σ => delta ν D b c (shell o r) y z (readPattern (shell o r) σ) * F σ) :=
  boundary_delta ν (shell_boundary o r) (fun _ hi => not_lt.mpr (mem_shell.mp hi).ge)
    hI (fun i hi => not_lt.mpr (hT i hi)) hc hF

theorem outer_boundary (o : Site) (r : ℕ) :
    Boundary {i | r < latticeRadius (i - o)} (shell o r) := by
  intro n i hi j hj
  change r < latticeRadius (i.val - o) at hi
  change ¬r < latticeRadius (j.val - o) at hj
  right
  rcases (not_lt.mp hj).eq_or_lt with he | hlt
  · exact Or.inl (mem_shell.mpr he)
  · exact Or.inr (IsingI.Harnack.cut o r j i hlt hi).symm

/-- Interior data change, with a common exterior report. -/
theorem outer_delta (o : Site) (r : ℕ)
    (hI : ∀ i ∈ I, r < latticeRadius (i - o)) (hT : ∀ i ∈ T, latticeRadius (i - o) ≤ r)
    (hc : DiffersOn T b c y z) (hF : SpinLocal I F) :
    expect ν D c z F - expect ν D b y F =
      expect ν D b y (fun σ => delta ν D b c (shell o r) y z (readPattern (shell o r) σ) * F σ) :=
  boundary_delta ν (outer_boundary o r) (fun _ hi => not_lt.mpr (mem_shell.mp hi).le)
    hI (fun i hi => not_lt.mpr (hT i hi)) hc hF

end StressTensor.Local.Screen
end
