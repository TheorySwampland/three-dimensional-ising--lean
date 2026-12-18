module

public import StressTensor.Affine.Exchange.Include
public import StressTensor.Affine.Exchange.RowTail

/-! A finite grid can have empty labels and can be in an arbitrary
orientation. Restricting the computation domain only needs to embed its
labels into the larger priority order. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Local (doubleIncrement)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

structure Frame (t : ℕ) where
  Label : Finset Site → Site → Type
  finite : ∀ D x, Fintype (Label D x)
  eq : ∀ D x, DecidableEq (Label D x)
  label : ∀ (D : Finset Site) (x : Site), ↥D → Label D x
  origin : ∀ D x, Label D x
  radius : ∀ D x i, label D x i = origin D x → latticeRadius (i.val-x) ≤ 3*t
  embed : ∀ {E D : Finset Site}, E ⊆ D → ∀ x, Label E x ↪ Label D x
  embed_origin : ∀ {E D : Finset Site} (h : E ⊆ D) (x : Site),
    embed h x (origin E x) = origin D x
  embed_label : ∀ {E D : Finset Site} (h : E ⊆ D) (x : Site) (i : ↥E),
    embed h x (label E x i) = label D x ⟨i.val,h i.property⟩

attribute [instance] Frame.finite Frame.eq

variable {s t : ℕ}

def axes (hs : 0 < s) (hle : s ≤ t) : Frame t where
  Label D x := Label D s x
  finite _ _ := inferInstance
  eq _ _ := inferInstance
  label D x := label D s x
  origin D x := origin D s x
  radius D x i hi := by
    have h := center_label D s x hs i
    rw [hi] at h
    have hh := UniqueCFT.Report.Seam.cell_radius h
    change 2*latticeRadius (i.val-x-s • (0:Site)) ≤ s at hh
    rw [smul_zero,sub_zero] at hh
    omega
  embed h x := labelEmbedding h s x
  embed_origin _ _ := rfl
  embed_label _ _ _ := rfl

def coupled (ν : CriticalState) (m : Mode) (s : ℕ) (p q : Frame t)
    (D : Finset Site) (x y : Site) : Operator :=
  doubleIncrement (table ν m D s t (p.label D x) (q.label D y))
    (p.origin D x) (q.origin D y)

def Frame.row (p : Frame t) (ν : CriticalState) (m : Mode) (s : ℕ)
    (q : Frame t) (A : Tensor) (D : Finset Site) (x : Site) : Reading :=
  coupled ν m s p q D x 0 (velocity A 0)

theorem Mode.width_pos (m : Mode) (hs : 0 < s) (ht : 0 < t) : 0 < m.width s t := by
  cases m
  · exact hs
  · exact ht

theorem Mode.width_le (m : Mode) (hle : s ≤ t) : m.width s t ≤ t := by
  cases m
  · exact hle
  · exact le_rfl

theorem coupled_axes (ν : CriticalState) (m : Mode) (hs : 0 < s) (hle : s ≤ t)
    (D : Finset Site) (x y : Site) :
    coupled ν m s (axes (m.width_pos hs (hs.trans_le hle)) (m.width_le hle))
      (axes (hs.trans_le hle) le_rfl) D x y = mixed ν m D s t x y := rfl

end StressTensor.Affine.Exchange
end
