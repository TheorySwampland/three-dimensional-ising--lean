module

public import UniqueCFT.Lattice.Report.Arc.Separation.Envelope
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Positivity

/-! Operations on families of rapidly localized readings. Continuity
is needed on each scalar row, with no common choice of input gauge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Separation.Scale

open QFTModel.Ising3D Null TensorProduct
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical TensorProduct

variable {ι κ τ : Type*} {s : Scale ι} {A Y : Type} [CommRing A] [Algebra ℝ A]

local instance (priority := high) (Y : Type) : TopologicalSpace ↥(localized Y) := localTopology Y

def Rows (s : Scale ι) (F : ι → A ⊗[ℝ] ↥(localized Y)) : Prop :=
  ∀ (l : A →ₗ[ℝ] ℝ) (p : ℕ), s.Bound (fun i => gauge p (coefficient l (F i)))

variable {F G : ι → A ⊗[ℝ] ↥(localized Y)}

theorem Rows.slow (h : s.Rows F) : s.coarse.Rows F := fun l p => (h l p).slow

theorem Rows.pull (h : s.Rows F) (u : κ → ι) : (s.pull u).Rows (fun i => F (u i)) :=
  fun l p => (h l p).pull u

theorem Rows.congr (h : s.Rows F) (he : ∀ i, F i = G i) : s.Rows G := (funext he : F = G) ▸ h

theorem Rows.value (h : s.Rows F) (x : ι → Site → Y) :
    s.Value (fun i => eval (x i) (F i)) := by
  intro l
  simp only [eval_coefficient]
  exact (h l 0).le fun _ => gauge_point _ _ _

theorem const_rows (s : Scale ι) (v : A ⊗[ℝ] ↥(localized Y)) : s.coarse.Rows (fun _ => v) :=
  fun l p => s.constant (gauge p (coefficient l v))

theorem Rows.zero (s : Scale ι) : s.Rows (fun _ => (0 : A ⊗[ℝ] ↥(localized Y))) := by
  intro l p
  simp only [map_zero]
  exact s.zero

theorem Rows.add (hf : s.Rows F) (hg : s.Rows G) : s.Rows (fun i => F i + G i) := by
  intro l p
  simp only [map_add]
  refine ((hf l p).add (hg l p)).le fun i => ?_
  rw [abs_of_nonneg (apply_nonneg _ _)]
  exact map_add_le_add _ _ _

theorem Rows.sub (hf : s.Rows F) (hg : s.Rows G) : s.Rows (fun i => F i - G i) := by
  intro l p
  simp only [map_sub]
  refine ((hf l p).add (hg l p)).le fun i => ?_
  rw [abs_of_nonneg (apply_nonneg _ _),sub_eq_add_neg]
  exact (map_add_le_add _ _ _).trans_eq (by rw [map_neg_eq_map])

theorem sum_rows {U : τ → ι → A ⊗[ℝ] ↥(localized Y)}
    (t : Finset τ) (h : ∀ k, s.Rows (U k)) : s.Rows (fun i => ∑ k ∈ t, U k i) := by
  induction t using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact Rows.zero _
  | @insert k t hk ih => simp only [Finset.sum_insert hk]; exact (h k).add ih

theorem Rows.smul (hf : s.Rows F) (c : A) : s.Rows (fun i => c • F i) := by
  intro l p
  simp only [coefficient_smul]
  exact hf _ _

theorem Rows.shift (hf : s.Rows F) (u : ι → Site)
    (hu : ∀ p : ℕ, s.coarse.Bound (fun i => (1+(latticeRadius (u i):ℝ))^p)) :
    s.Rows (fun i => shiftA A Y (u i) (F i)) := by
  intro l p
  simp only [shiftA,coefficient_baseChange]
  refine ((hf l p).left ((hu p).const_mul 2)).le fun i => ?_
  rw [abs_of_nonneg (apply_nonneg _ _)]
  exact shiftMap_bound _ _ _

theorem Rows.map [FiniteDimensional ℝ A] {R : Module.End A (A ⊗[ℝ] ↥(localized Y))}
    (hf : s.Rows F) (hR : ContinuousRows R) : s.Rows (fun i => R (F i)) := by
  let b := Module.finBasis ℝ A
  let U := fun k i => R (b k ⊗ₜ[ℝ] coefficient (b.coord k) (F i))
  have h (k) : s.Rows (U k) := by
    intro l p
    obtain ⟨q,C,_,hc⟩ := gauge_of_continuous (F := entryMap R (b k) l) (hR (b k) l) p
    refine ((hf (b.coord k) q).const_mul C).le fun i => ?_
    rw [abs_of_nonneg (apply_nonneg _ _)]
    exact hc _
  refine (sum_rows Finset.univ h).congr fun i => ?_
  simp only [U,← map_sum,reassemble]

theorem prod_coefficient (l : A →ₗ[ℝ] ℝ) (c : A) (f : ↥(localized Y))
    (g : A ⊗[ℝ] ↥(localized Y)) :
    coefficient l (prod A Y (c ⊗ₜ[ℝ] f) g) =
      prodReal Y f (coefficient (l.comp (LinearMap.mulLeft ℝ c)) g) := by
  apply Subtype.ext
  funext x
  rw [←eval_coefficient,eval_prod,eval_tmul,smul_mul_assoc,map_smul,smul_eq_mul,
    prodReal_val,Pi.mul_apply,←eval_coefficient]
  rfl

theorem Rows.prod [FiniteDimensional ℝ A] (hf : s.Rows F) (hg : s.coarse.Rows G) :
    s.Rows (fun i => Arc.prod A Y (F i) (G i)) := by
  let b := Module.finBasis ℝ A
  let U := fun k i => Arc.prod A Y (b k ⊗ₜ[ℝ] coefficient (b.coord k) (F i)) (G i)
  have h (k) : s.Rows (U k) := by
    intro l p
    simp only [U,prod_coefficient]
    refine (((hf (b.coord k) p).const_mul 2).mul
      (hg (l.comp (LinearMap.mulLeft ℝ (b k))) p)).le fun i => ?_
    rw [abs_of_nonneg (apply_nonneg _ _)]
    exact gauge_prodReal _ _ _
  refine (sum_rows Finset.univ h).congr fun i => ?_
  simp only [U,← LinearMap.sum_apply,← map_sum,reassemble]

theorem Rows.left [FiniteDimensional ℝ A] (hf : s.Rows F) (hg : s.coarse.Rows G) :
    s.Rows (fun i => Arc.prod A Y (G i) (F i)) :=
  (hf.prod hg).congr fun _ => prod_comm _ _

end UniqueCFT.Report.Arc.Separation.Scale
end
