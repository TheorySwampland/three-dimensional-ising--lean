module

public import UniqueCFT.Lattice.Report.Polymer.Compact
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-! The real form consists of precisely those polymer readings with
real values at every exterior configuration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Set Filter
open scoped Classical Topology

variable {A : Type} {r s C : ℝ} [Fact (1 < r)]

namespace Space

def real (A : Type) (r : ℝ) [Fact (1 < r)] : Submodule ℝ (Space A r) where
  carrier := {z | ∀ a, (read r a z).im = 0}
  zero_mem' := by intro a; rw [map_zero,Complex.zero_im]
  add_mem' := by
    intro z v hz hv a
    rw [map_add,Complex.add_im,hz a,hv a,add_zero]
  smul_mem' := by
    intro c z hz a
    rw [show read r a (c • z) = c • read r a z from ((read r a).restrictScalars ℝ).map_smul c z,
      Complex.smul_im,hz a,smul_zero]

theorem real_closed (A : Type) (r : ℝ) [Fact (1 < r)] :
    IsClosed (real A r : Set (Space A r)) := by
  change IsClosed {z : Space A r | ∀ a, (read r a z).im = 0}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun a =>
    isClosed_eq (Complex.continuous_im.comp (read r a).continuous) continuous_const

end Space

abbrev RealSpace (A : Type) (r : ℝ) [Fact (1 < r)] := ↥(Space.real A r)

namespace RealSpace

instance complete : CompleteSpace (RealSpace A r) := (Space.real_closed A r).completeSpace_coe

def embed : RealSpace A r →L[ℝ] Space A r := (Space.real A r).subtypeL

theorem embed_injective : Function.Injective (embed (A := A) (r := r)) :=
  fun _ _ he => Subtype.ext he

@[simp] theorem norm_embed (z : RealSpace A r) : ‖embed z‖ = ‖z‖ := rfl

@[simp] theorem im_embed (z : RealSpace A r) (x : Site → A) :
    (Space.read r x (embed z)).im = 0 := z.property x

def read (r : ℝ) [Fact (1 < r)] (x : Site → A) : RealSpace A r →L[ℝ] ℝ :=
  Complex.reCLM.comp (((Space.read r x).restrictScalars ℝ).comp embed)

theorem read_eq (z : RealSpace A r) (x : Site → A) :
    read r x z = (Space.read r x (embed z)).re := rfl

@[simp] theorem coe_read (z : RealSpace A r) (x : Site → A) :
    (read r x z : ℂ) = Space.read r x (embed z) :=
  Complex.ext rfl (z.im_embed x).symm

@[ext] theorem ext {z v : RealSpace A r} (h : ∀ x, read r x z = read r x v) : z = v := by
  apply embed_injective
  apply Space.ext
  intro x
  rw [← coe_read,← coe_read,h x]

theorem controlled (z : RealSpace A r) (C : ℝ) :
    Controlled r (fun x => (read r x z : ℂ)) C ↔ ‖z‖ ≤ C := by
  simp_rw [coe_read]
  exact Space.controlled (embed z) C

theorem self (z : RealSpace A r) : Controlled r (fun x => (read r x z : ℂ)) ‖z‖ :=
  (controlled z _).mpr le_rfl

theorem read_le (x : Site → A) (z : RealSpace A r) : ‖read r x z‖ ≤ ‖z‖ := by
  rw [← Complex.norm_real,coe_read]
  exact Space.read_le _ _

theorem compact [Fintype A] (h : r < s) (C : ℝ) :
    IsCompact {z : RealSpace A r | Controlled s (fun x => (read r x z : ℂ)) C} := by
  simp_rw [coe_read]
  exact (Space.real_closed A r).isClosedEmbedding_subtypeVal.isCompact_preimage
    (Space.compact h C)

end RealSpace

def Controlled.realLift {f : (Site → A) → ℝ}
    (h : Controlled r (fun x => (f x : ℂ)) C) : RealSpace A r :=
  ⟨h.lift,fun _ => rfl⟩

@[simp] theorem Controlled.read_realLift {f : (Site → A) → ℝ}
    (h : Controlled r (fun x => (f x : ℂ)) C) (x : Site → A) :
    RealSpace.read r x h.realLift = f x := rfl

theorem Controlled.norm_realLift {f : (Site → A) → ℝ}
    (h : Controlled r (fun x => (f x : ℂ)) C) : ‖h.realLift‖ ≤ C := h.norm_lift

end UniqueCFT.Report.Polymer
end
