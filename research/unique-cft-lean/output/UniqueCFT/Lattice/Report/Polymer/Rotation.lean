module

public import UniqueCFT.Lattice.Report.Polymer.Embedding
public import UniqueCFT.Lattice.Report.Polymer.Projection
public import UniqueCFT.Lattice.Report.Projection.Parity

/-! Sitewise changes preserve the polymer norm bound. Spin reversal
and subsequent restoration of the marked letter agree exactly with
the radial operation on every layer. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer.RealSpace

open QFTModel.Ising3D
open Radial (Weight)
open scoped Classical

variable {A B : Type} {r : ℝ} [Fact (1 < r)]

def precompose (u : (Site → B) → Site → A) (hu : ∀ x y i, x i = y i → u x i = u y i) :
    RealSpace A r →L[ℝ] RealSpace B r :=
  LinearMap.mkContinuous
    ({ toFun := fun z : RealSpace A r => ((self z).precompose u hu).realLift
       map_add' := by
         intro z v
         apply ext
         intro x
         exact (read r (u x)).map_add z v
       map_smul' := by
         intro c z
         apply ext
         intro x
         rw [RingHom.id_apply,(read r x).map_smul c _]
         exact (read r (u x)).map_smul c z } : RealSpace A r →ₗ[ℝ] RealSpace B r)
    1 (fun z => by rw [one_mul]; exact ((self z).precompose u hu).norm_realLift)

@[simp] theorem read_precompose (u : (Site → B) → Site → A)
    (hu : ∀ x y i, x i = y i → u x i = u y i) (z : RealSpace A r) (x : Site → B) :
    read r x (precompose u hu z) = read r (u x) z := rfl

variable {ν : CriticalState} {p : NormalizationTest} (P : Protocol ν p) (a : P.menu.A)

def reversal : RealSpace P.menu.A r →L[ℝ] RealSpace P.menu.A r :=
  precompose (fun x => P.menu.flip ∘ x) (fun _ _ _ h => congrArg P.menu.flip h) -
    precompose (fun x => P.menu.flip ∘ Function.update x 0 a) (by
      intro x y i h
      apply congrArg P.menu.flip
      by_cases hi : i = 0
      · subst i
        simp
      rw [Function.update_of_ne hi,Function.update_of_ne hi,h])

def rotate : RealSpace P.menu.A r →L[ℝ] RealSpace P.menu.A r :=
  (1/2 : ℝ) • (ContinuousLinearMap.id ℝ _ + reversal P a)

theorem read_rotate (z : RealSpace P.menu.A r) (x : Site → P.menu.A) :
    read r x (rotate P a z) =
      (1/2) * (read r x z + (read r (P.menu.flip ∘ x) z -
        read r (P.menu.flip ∘ Function.update x 0 a) z)) := by
  simp only [rotate,reversal,smul_apply,add_apply,
    sub_apply,ContinuousLinearMap.id_apply,map_smul,map_add,map_sub,
    read_precompose,smul_eq_mul]

variable (w : Weight) (hw : w.value < r) (z : RealSpace P.menu.A r)

set_option synthInstance.maxHeartbeats 100000

include hw

theorem embedding_reversal :
    embedding a w hw (reversal P a z) = Projection.reversal P w a (embedding a w hw z) := by
  apply lp.ext
  funext n y
  rw [embedding_apply,Projection.reversal_apply]
  simp only [reversal,sub_apply,map_sub,read_precompose,radial_read]

theorem embedding_rotate :
    embedding a w hw (rotate P a z) = Projection.symmetry P w a (embedding a w hw z) := by
  rw [rotate,Projection.symmetry,smul_apply,smul_apply,
    add_apply,add_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply,map_smul,map_add,embedding_reversal]

theorem rotate_fixed {s : ℕ} (W : Allowed P s) (he : embedding a w hw z = W.radial w a) :
    rotate P a z = z := by
  apply embedding_injective a w hw
  rw [embedding_rotate,he,Projection.symmetry_fixed]

end UniqueCFT.Report.Polymer.RealSpace
end
