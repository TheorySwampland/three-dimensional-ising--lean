module

public import StressTensor.Affine.Exchange.Restrict
public import StressTensor.Affine.Exchange.Input

/-! Restriction of the two label sets to a smaller computation domain.
The distinguished label survives even when its cell is empty. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open QFTModel.Ising3D
open UniqueCFT.Observation (averageIncrement)
open StressTensor.Local (doubleIncrement)
open scoped NNRat

variable {D E : Finset Site} (h : E ⊆ D) (s : ℕ) (o : Site)

theorem centers_included (h : E ⊆ D) (s : ℕ) (o : Site) :
    centers E s o ⊆ centers D s o :=
  Finset.insert_subset_insert _ (Finset.image_mono _ h)

def labelEmbedding (h : E ⊆ D) (s : ℕ) (o : Site) : Label E s o ↪ Label D s o :=
  ⟨fun i => ⟨i.val,centers_included h s o i.property⟩,
    fun _ _ he => Subtype.ext (congrArg (fun i : Label D s o => i.val) he)⟩

@[simp] theorem labelEmbedding_origin :
    labelEmbedding h s o (origin E s o) = origin D s o := rfl

@[simp] theorem labelEmbedding_label (i : ↥E) :
    labelEmbedding h s o (label E s o i) = label D s o ⟨i.val,h i.property⟩ := rfl

theorem visible_restrict (P : Finset (Label D s o)) (i : ↥E) :
    (⟨i.val,h i.property⟩ : ↥D) ∈ visible D (label D s o) P ↔
      i ∈ visible E (label E s o) (restrictMask (labelEmbedding h s o) P) := by
  simp [visible]

theorem level_restrict (a b : ℝ) (P : Finset (Label D s o)) (i : ↥E) :
    level (label D s o) a b P i.val =
      level (label E s o) a b (restrictMask (labelEmbedding h s o) P) i.val := by
  rw [level_apply _ _ _ _ (⟨i.val,h i.property⟩ : ↥D), level_apply _ _ _ _ i]
  simp only [mem_restrictMask, labelEmbedding_label]

variable {ι κ ι' κ' A : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ']
    [AddCommGroup A] [Module ℚ≥0 A]

theorem double_restrict (e : ι ↪ ι') (f : κ ↪ κ') (L : Finset ι → Finset κ → A)
    (i : ι) (j : κ) :
    doubleIncrement (fun P Q => L (restrictMask e P) (restrictMask f Q)) (e i) (f j) =
      doubleIncrement L i j := by
  unfold doubleIncrement
  simp_rw [average_restrict f]
  exact average_restrict e (fun P => averageIncrement (L P) j) i

end StressTensor.Affine.Exchange
end
