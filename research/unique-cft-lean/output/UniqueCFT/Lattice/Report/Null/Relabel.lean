module

public import UniqueCFT.Lattice.Report.Null.Resampling.RegularEnergy
public import UniqueCFT.Lattice.Report.Null.TableParity

/-! A simultaneous relabeling of sites and outcomes. Symmetry of a
radial state is an equality of differences of log likelihoods, so the
distinguished letter need not itself be fixed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D Radial
open scoped Classical TensorProduct

structure Relabel (Y : Type) where
  site : Equiv.Perm Site
  letter : Equiv.Perm Y
  additive : ∀ i j, site (i+j) = site i + site j
  box_iff : ∀ m i, site i ∈ box m ↔ i ∈ box m
  cell_iff : ∀ {n : ℕ}, Odd n → ∀ i, site i ∈ Seam.cell n 0 ↔ i ∈ Seam.cell n 0

namespace Relabel

variable {A Y : Type} [CommRing A] [Algebra ℝ A] (r : Relabel Y)

def table (x : Site → Y) : Site → Y := r.letter ∘ x ∘ r.site.symm

theorem table_site (x : Site → Y) (d : Site) : r.table x (r.site d) = r.letter (x d) := by
  simp only [table,Function.comp_apply,Equiv.symm_apply_apply]

theorem box_symm (m : ℕ) (i : Site) (hi : i ∈ box m) : r.site.symm i ∈ box m := by
  apply (r.box_iff _ _).mp
  rwa [Equiv.apply_symm_apply]

def reading : Module.End ℝ (localized Y) := tableMotion r.site.symm r.box_symm r.letter

theorem reading_apply (f : ↥(localized Y)) (x : Site → Y) :
    (r.reading f).val x = f.val (r.table x) := rfl

theorem site_zero : r.site 0 = 0 := by
  have h := r.additive 0 0
  rw [zero_add] at h
  exact add_left_cancel (show r.site 0 + r.site 0 = r.site 0 + 0 by rw [←h,add_zero])

theorem site_nsmul (n : ℕ) (i : Site) : r.site (n • i) = n • r.site i := by
  induction n with
  | zero => rw [zero_smul,zero_smul,site_zero]
  | succ n ih => rw [succ_nsmul,succ_nsmul,additive,ih]

def spin (φ : Y → Y) (h : Function.Involutive φ) : Relabel Y where
  site := Equiv.refl _
  letter := h.toPerm _
  additive _ _ := rfl
  box_iff _ _ := Iff.rfl
  cell_iff _ _ := Iff.rfl

theorem spin_reading (φ : Y → Y) (h : Function.Involutive φ) :
    (spin φ h).reading = tableSpin φ := rfl

variable [Fintype Y]

def Symmetric (w : Weight) (v : Space Y) : Prop :=
  ∀ (x : Site → Y) (b c : Y),
    read w (Function.update (r.table x) 0 (r.letter b)) v -
      read w (Function.update (r.table x) 0 (r.letter c)) v =
    read w (Function.update x 0 b) v - read w (Function.update x 0 c) v

def SymmetricRing (w : Weight) (q : A ⊗[ℝ] Space Y) : Prop :=
  ∀ l : A →ₗ[ℝ] ℝ, r.Symmetric w (coefficient l q)

end Relabel

end UniqueCFT.Report.Null
end
