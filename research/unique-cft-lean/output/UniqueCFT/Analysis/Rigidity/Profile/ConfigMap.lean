module

public import UniqueCFT.Analysis.Rigidity.Profile.Separation
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Evaluation, adjoining and dropping one mark are linear maps of
the configuration spaces. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable (ι : Type*)

def placeL (i : ι) : Config ι →L[ℝ] Vector where
  toFun x := place x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_place i

def extendL : Config ι × Vector →L[ℝ] Config (Option ι) where
  toFun p := extend p.1 p.2
  map_add' := by
    intro a b
    funext j
    rcases j with ⟨_|i,k⟩ <;> rfl
  map_smul' := by
    intro c a
    funext j
    rcases j with ⟨_|i,k⟩ <;> rfl
  cont := by
    apply continuous_pi
    rintro ⟨_|i,k⟩
    · exact (continuous_apply k).comp continuous_snd
    exact (continuous_apply (i,k)).comp continuous_fst

def dropL : Config (Option ι) →L[ℝ] Config ι where
  toFun := drop
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun j => continuous_apply (some j.1,j.2)

variable {ι}

theorem placeL_apply (i : ι) (x : Config ι) : placeL ι i x = place x i := rfl

theorem extendL_apply (x : Config ι) (v : Vector) : extendL ι (x,v) = extend x v := rfl

theorem dropL_apply (x : Config (Option ι)) : dropL ι x = drop x := rfl

theorem place_deriv (i : ι) (x : Config ι) : HasFDerivAt (fun y => place y i) (placeL ι i) x :=
  (placeL ι i).hasFDerivAt

theorem extend_deriv (x : Config ι) (v : Vector) :
    HasFDerivAt (fun p : Config ι × Vector => extend p.1 p.2) (extendL ι) (x,v) :=
  (extendL ι).hasFDerivAt

theorem drop_deriv (x : Config (Option ι)) : HasFDerivAt drop (dropL ι) x :=
  (dropL ι).hasFDerivAt

variable [Fintype ι]

theorem extend_norm (x : Config ι) (v : Vector) :
    ‖extend x v‖ = max ‖x‖ ‖v‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (le_max_of_le_right (norm_nonneg _))).mpr
    rintro ⟨_|i,k⟩
    · exact (norm_le_pi_norm v k).trans (le_max_right _ _)
    exact (norm_le_pi_norm x (i,k)).trans (le_max_left _ _)
  exact max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
    norm_le_pi_norm (extend x v) (some j.1,j.2)) (place_norm_le (extend x v) none)

end UniqueCFT.Rigidity.Profile
end
