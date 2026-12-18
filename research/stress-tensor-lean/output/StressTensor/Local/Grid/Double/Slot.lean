module

public import StressTensor.Local.Grid.Double.Pair

/-! A binary mark selects the unique copy of the observation receiving
the spin at a given site.  Once that indicator is removed, the remaining
moment is exactly the previously controlled one-grid tensor. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Grid.Double

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open StressTensor.Affine (Space signal rawSignal prior strength State select)
open UniqueCFT.Entropy (readPattern)
open UniqueCFT.Overlap (weightedMoment)

variable {s M : ℕ} {D : Finset Site} (hD : D ⊆ Box s M)
    (ν : CriticalState) (T : Finset ↥D)

def active (T : Finset ↥D) : Finset Site := T.image Subtype.val

theorem mem_active (i : Site) (hi : i ∈ D) : i ∈ active T ↔ (⟨i,hi⟩ : ↥D) ∈ T := by
  rw [active,Finset.mem_image]
  exact ⟨fun ⟨j,hj,he⟩ => (Subtype.ext he : j = ⟨i,hi⟩) ▸ hj,fun h => ⟨_,h,rfl⟩⟩

def branch (s : ℕ) (T : Finset ↥D) (z : Marked) : Bool :=
  decide ((grid s).site z.2 ∈ active T)

theorem point_read (σ : SpinConfiguration) (z : Marked) :
    readings hD ν T (readPattern (Affine.stencil D) σ) z =
      if z.1 = branch s T z then
        Real.sqrt 2 * Grid.profile ν s M D (readPattern (Affine.stencil (Box s M)) σ) z.2
      else 0 := by
  rw [Grid.observed]
  rcases z with ⟨j,x⟩
  have he := Affine.signal_read D (strength ν s) σ
  by_cases hi : (grid s).site x ∈ D
  · have hb := hD hi
    have ht := mem_active T _ hi
    by_cases hm : (⟨(grid s).site x,hi⟩ : ↥D) ∈ T <;> cases j <;>
      simp [readings,he,mapPoint,combine,spatial,entry,embed_apply,extension,
        splice,rawSignal,strength,coefficient,branch,hb,hi,ht,hm,mul_assoc]
  cases j <;> simp [readings,he,mapPoint,combine,spatial,entry,embed_apply,extension,hi]

theorem moment_eq {k : ℕ} (x : Fin k → Marked) :
    moment hD ν T x = if ∀ i, (x i).1 = branch s T (x i) then
      (Real.sqrt 2)^k * tensor ν s M D (forget x) else 0 := by
  have h₁ := Affine.integral_state ν D (fun ω => ∏ i, readings hD ν T ω (x i))
  have h₂ := Affine.integral_state ν (Box s M)
    (fun ω => ∏ i, Grid.profile ν s M D ω (forget x i))
  simp only [moment,tensor,weightedMoment,Pi.one_apply,mul_one,← h₁,← h₂,point_read]
  split
  · next h =>
      simp only [h,ite_true,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
        Fintype.card_fin,integral_const_mul,forget]
  · next h =>
      obtain ⟨i,hi⟩ := not_forall.mp h
      have hz (σ : SpinConfiguration) :
          (∏ j, if (x j).1 = branch s T (x j) then Real.sqrt 2 *
            Grid.profile ν s M D (readPattern (Affine.stencil (Box s M)) σ) (x j).2
            else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
      simp only [hz,integral_zero]

theorem moment_le {k : ℕ} (x : Fin k → Marked) :
    |moment hD ν T x| ≤ |(Real.sqrt 2)^k| * |tensor ν s M D (forget x)| := by
  rw [moment_eq]
  split
  · exact (abs_mul _ _).le
  rw [abs_zero]
  exact mul_nonneg (abs_nonneg _) (abs_nonneg _)

end StressTensor.Local.Grid.Double
