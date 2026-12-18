module

public import StressTensor.Affine.Cell
public import StressTensor.Unit.Cell
public import UniqueCFT.Lattice.Report.Response.Block.Panel
public import UniqueCFT.Lattice.Sharp.Dose

/-! The rounded power-width choice in the original spin units. The
signals use the inverse standard deviation at the specified axial scale.
No finite volume replaces the infinite-volume spin marginal. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Response.Block (owner)
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Sharp (amplitude)

variable (ν : CriticalState) (D : Finset Site) (s : ℕ) (o : Site)

/-- The coarse centers of the partition meeting the observed set.
An unused center, if present, has zero increment. -/
def centers := insert (0 : Site) (D.image fun i => owner s (i - o))

abbrev Label := ↥(centers D s o)

def origin : Label D s o := ⟨0, Finset.mem_insert_self _ _⟩

def label (i : ↥D) : Label D s o :=
  ⟨owner s (i.val - o), Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ i.property)⟩

def center (j : Label D s o) : Site := o + s • j.val

theorem center_label (hs : 0 < s) (i : ↥D) :
    i.val - o ∈ UniqueCFT.Report.Seam.cell s (label D s o i).val :=
  UniqueCFT.Report.Response.Block.owner_mem hs _

theorem center_origin : center D s o (origin D s o) = o := by simp [center, origin]

/-- The finite observed box has physical radius at most M in units of s. -/
def domain (M : ℝ) := box ⌊(s : ℝ) * M⌋₊

/-- The signal in detector units is σᵢ / √(s³ qₛ). -/
def strength : Site → ℝ := fun _ => amplitude ν s

theorem strength_pos (hs : 0 < s) (i : Site) : 0 < strength ν s i :=
  UniqueCFT.Sharp.amplitude_pos ν (by exact_mod_cast hs)

variable (M : ℝ) (A : Tensor)

/-- Centered, truncated, noise-integrated affine increment at the origin,
before applying its cell-volume normalization. -/
def affineIncrement : SpinConfiguration → ℝ :=
  cell ν (domain s M) (strength ν s) (velocity A 0) 0
    (label (domain s M) s 0) (origin (domain s M) s 0)

theorem increment_local : SpinLocal (domain s M) (affineIncrement ν s M A) :=
  cell_local _ _ _ _ _ _ _

theorem increment_centered :
    (∫ σ, affineIncrement ν s M A σ ∂ν.val.toMeasure) = 0 :=
  cell_mean _ _ _ _ _ _ _

/-- Noise-integrated one-cell template, including the s⁻³ factor. -/
def fixed : SpinConfiguration → ℝ :=
  ((s : ℝ) ^ (-3 : ℝ)) • affineIncrement ν s M A

theorem fixed_local : SpinLocal (domain s M) (fixed ν s M A) :=
  fun σ τ e => congrArg (((s : ℝ) ^ (-3 : ℝ)) * ·) (increment_local ν s M A σ τ e)

theorem fixed_centered :
    (∫ σ, fixed ν s M A σ ∂ν.val.toMeasure) = 0 := by
  simp only [fixed, Pi.smul_apply, smul_eq_mul, integral_const_mul, increment_centered, mul_zero]

theorem velocity_add (B : Tensor) : velocity (A + B) o = velocity A o + velocity B o :=
  funext fun _ => Matrix.add_mulVec _ _ _

theorem velocity_smul (c : ℝ) : velocity (c • A) o = c • velocity A o :=
  funext fun _ => Matrix.smul_mulVec _ _ _

theorem fixed_add (B : Tensor) :
    fixed ν s M (A + B) = fixed ν s M A + fixed ν s M B := by
  have he : affineIncrement ν s M (A + B) =
      affineIncrement ν s M A + affineIncrement ν s M B := by
    unfold affineIncrement
    rw [velocity_add, ← cell_add, add_zero]
  rw [fixed, he, smul_add]
  rfl

theorem fixed_smul (c : ℝ) : fixed ν s M (c • A) = c • fixed ν s M A := by
  have he : affineIncrement ν s M (c • A) = c • affineIncrement ν s M A := by
    unfold affineIncrement
    rw [velocity_smul, ← cell_smul, smul_zero]
  rw [fixed, he, smul_comm]
  rfl

variable (l ω : ℝ)

/-- The actual odd lattice width, not a real-valued idealization of it. -/
def side (l R : ℝ) := Unit.oddWidth (R ^ (1 - l))

theorem side_odd (R : ℝ) : Odd (side l R) := Unit.oddWidth_odd _

theorem side_pos (R : ℝ) : 0 < side l R := (side_odd l R).pos

theorem side_cast (R : ℝ) : (side l R : ℝ) = Unit.width l R := rfl

def cutoff (l ω R : ℝ) := (R / Unit.width l R) ^ ω

/-- Unit (3), in the support interface used by the exterior fitting step. -/
def profile (ν : CriticalState) (l ω : ℝ) (A : Tensor) : Unit.Cell where
  radius R := Unit.width l R * cutoff l ω R
  value R := fixed ν (side l R) (cutoff l ω R) A
  support R := fixed_local ν (side l R) (cutoff l ω R) A

theorem profile_centered (R : ℝ) :
    (∫ σ, (profile ν l ω A).value R σ ∂ν.val.toMeasure) = 0 :=
  fixed_centered _ _ _ _

end StressTensor.Affine
end
