module

public import UniqueCFT.Lattice.Mirror.Cylinder
public import NonzeroQFT.EuclideanLatticeTranslation

/-! Translation invariance of arbitrary real finite-spin readings in
the critical state. Peeling off one binary coordinate reduces the claim
to translation invariance of spin monomials. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open MeasureTheory

/-- Translate the support of a reading by a lattice vector. -/
def shiftReading (d : Site) (F : SpinConfiguration → ℝ) (σ : SpinConfiguration) :=
  F (fun x => σ (x + d))

variable {S T : Finset Site} {F H : SpinConfiguration → ℝ}

theorem SpinLocal.shift (hF : SpinLocal S F) (d : Site) :
    SpinLocal (translate d S) (shiftReading d F) := by
  intro σ τ h
  exact hF _ _ fun x hx => h _ (mem_translate.mpr (by simpa using hx))

theorem SpinLocal.product (hF : SpinLocal S F) (hH : SpinLocal T H) :
    SpinLocal (S ∪ T) (fun σ => F σ * H σ) :=
  (hF.mono Finset.subset_union_left).mul (hH.mono Finset.subset_union_right)

private def weightedTest {n : ℕ} (z : Fin n → Site) (F : SpinConfiguration → ℝ)
    (σ : SpinConfiguration) :=
  (∏ i, spinValue σ (z i)) * F σ

private theorem local_weighted {n : ℕ} (z : Fin n → Site) (hF : SpinLocal S F) :
    SpinLocal (Finset.univ.image z ∪ S) (weightedTest z F) := by
  have hl : SpinLocal (Finset.univ.image z) (fun σ => ∏ i, spinValue σ (z i)) := by
    intro σ τ h
    exact Finset.prod_congr rfl fun i hi => by
      rw [spinValue, spinValue, h _ (Finset.mem_image_of_mem z hi)]
  exact hl.product hF

private theorem split_binary {x : Site} (hF : SpinLocal (insert x S) F) :
    ∃ A B : SpinConfiguration → ℝ, SpinLocal S A ∧ SpinLocal S B ∧
      ∀ σ, F σ = A σ + spinValue σ x * B σ := by
  let f (b : Bool) (σ : SpinConfiguration) := F (Function.update σ x b)
  have hl (b : Bool) : SpinLocal S (f b) := by
    intro σ τ h
    apply hF
    intro y hy
    by_cases he : y = x
    · simp [he]
    rw [Function.update_of_ne he, Function.update_of_ne he]
    exact h y ((Finset.mem_insert.mp hy).resolve_left he)
  refine ⟨fun σ => (f true σ + f false σ) / 2, fun σ => (f true σ - f false σ) / 2,
    fun σ τ h => by simp only [hl true σ τ h, hl false σ τ h],
    fun σ τ h => by simp only [hl true σ τ h, hl false σ τ h], ?_⟩
  intro σ
  have he : f (σ x) σ = F σ := by simp [f]
  cases hx : σ x <;> rw [hx] at he <;> simp only [spinValue, hx, he] <;> norm_num <;> ring

private theorem weighted_translate (ν : CriticalState) (d : Site) (S : Finset Site) :
    ∀ F : SpinConfiguration → ℝ, SpinLocal S F → ∀ (n : ℕ) (z : Fin n → Site),
    (∫ σ, shiftReading d (weightedTest z F) σ ∂ν.val.toMeasure) =
      ∫ σ, weightedTest z F σ ∂ν.val.toMeasure := by
  induction S using Finset.induction_on with
  | empty =>
    intro F hF n z
    have hc (σ : SpinConfiguration) : F σ = F (fun _ => false) :=
      hF σ _ (by simp)
    let c := F (fun _ => false)
    have hw (σ : SpinConfiguration) : weightedTest z F σ = (∏ i, spinValue σ (z i)) * c :=
      congrArg (_ * ·) (hc σ)
    simp only [shiftReading, hw, integral_mul_const]
    exact congrArg (· * c) (ν.tupleMoment_translate z d)
  | @insert x S _ ih =>
    intro F hF n z
    obtain ⟨A, B, hA, hB, hsplit⟩ := split_binary hF
    let z' : Fin (n + 1) → Site := Fin.cons x z
    have hw (σ : SpinConfiguration) :
        weightedTest z F σ = weightedTest z A σ + weightedTest z' B σ := by
      simp only [weightedTest, z', Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hsplit]
      ring
    have hs (σ : SpinConfiguration) : shiftReading d (weightedTest z F) σ =
        shiftReading d (weightedTest z A) σ + shiftReading d (weightedTest z' B) σ :=
      hw _
    have h₁ := local_weighted z hA
    have h₂ := local_weighted z' hB
    simp_rw [hs, hw]
    rw [integral_add ((h₁.shift d).integrable ν.val) ((h₂.shift d).integrable ν.val),
      integral_add (h₁.integrable ν.val) (h₂.integrable ν.val),
      ih A hA n z, ih B hB _ z']

/-- A translated cylinder reading has exactly the same expectation. -/
theorem SpinLocal.integral_translate (hF : SpinLocal S F) (ν : CriticalState) (d : Site) :
    (∫ σ, shiftReading d F σ ∂ν.val.toMeasure) = ∫ σ, F σ ∂ν.val.toMeasure := by
  simpa only [shiftReading, weightedTest, Fin.prod_univ_zero, one_mul] using
    weighted_translate ν d S F hF 0 Fin.elim0

end UniqueCFT.Mixing
end
