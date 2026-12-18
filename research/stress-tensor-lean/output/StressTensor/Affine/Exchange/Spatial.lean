module

public import StressTensor.Affine.Exchange.Raw

/-! The spatial estimate can be based at either active window site.
The second center is allowed to lie in a cut cell at the boundary.
A row whose cell misses the observation box vanishes exactly. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open QFTModel.Ising3D Locality
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Observation (averageIncrement cellIncrement)
open UniqueCFT.Report.Response (size)
open StressTensor.Local (doubleIncrement)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open IsingI.Harnack (radius_symm)

variable {ν : CriticalState} {A : Tensor} {s t : ℕ} {D : Finset Site}
    {x y z : Site} {α N B L : ℝ} (p q : Frame t) (m : Mode)

theorem absent_row (ν : CriticalState) (s : ℕ) (y : Site) (u : Speed)
    (hx : ∀ i : ↥D, 3*t < latticeRadius (i.val-x)) :
    coupled ν m s p q D x y u = 0 := by
  have he (P : Finset (p.Label D x)) :
      visible D (p.label D x) (insert (p.origin D x) P) = visible D (p.label D x) P := by
    ext i
    simp [visible, far_label p i (hx i)]
  let V := table ν m D s t (p.label D x) (q.label D y)
  have hv (P Q) : V (insert (p.origin D x) P) Q = V P Q := by
    cases m <;> simp only [V, table, grid, precision, he]
  change doubleIncrement V (p.origin D x) (q.origin D y) u = 0
  have hz : doubleIncrement V (p.origin D x) (q.origin D y) = 0 := by
    simp only [doubleIncrement, averageIncrement, cellIncrement, hv, sub_self,
      Finset.expect_const_zero]
  rw [hz, LinearMap.zero_apply]

theorem coupled_spatial (hd : Dosed ν s t α) (hs : Spatial ν A t α 27 N B)
    (hl : (t:ℝ) ≤ L) (hw : Window D y L ∨ Window D x L)
    (hxy : (latticeRadius (x-y):ℝ) ≤ 16*L) (hz : z ∈ ({x,y} : Finset Site)) :
    size ν (coupled ν m s p q D x y (velocity A z)) ≤
      B * (1+(latticeRadius (x-y):ℝ)/t)^(-N) := by
  rw [coupled_center]
  apply fluctuation_size
  apply double_l2
  intro P Q
  let i := p.origin D x
  let j := q.origin D y
  let H := setting ν m s p q D x y
  have hv (S U) : Valid ν t α 27 (H S U) := setting_valid m p q S U hd
  have hr (U) : Change (H P U) (H (insert i P) U) x t := change_row m p q P U
  have hc (S) : Change (H S Q) (H S (insert j Q)) y t := change_column m p q S Q
  rcases hw with hy|hx
  · exact hs D x y L hl hy hxy z hz
      (H P Q) (H (insert i P) Q) (H P (insert j Q)) (H (insert i P) (insert j Q))
      (hv _ _) (hv _ _) (hv _ _) (hv _ _) (hr _) (hr _) (hc _) (hc _)
  have hyx : (latticeRadius (y-x):ℝ) ≤ 16*L := by rw [radius_symm]; exact hxy
  have hz' : z ∈ ({y,x} : Finset Site) := by simpa [Finset.mem_insert, or_comm] using hz
  have he := hs D y x L hl hx hyx z hz'
    (H P Q) (H P (insert j Q)) (H (insert i P) Q) (H (insert i P) (insert j Q))
    (hv _ _) (hv _ _) (hv _ _) (hv _ _) (hc _) (hc _) (hr _) (hr _)
  rw [radius_symm y x] at he
  exact he.congr (.of_forall fun _ => sub_sub_sub_comm _ _ _ _)

theorem coupled_shrink {E : Finset Site} {l : ℝ} (hd : Dosed ν s t α)
    (hs : Shrink ν A t α 27 N B) (h : E ⊆ D) (ht : (t:ℝ) ≤ l) (hl : l ≤ L)
    (hw : Window D y L) (he : Window E y l) (x : Site) :
    size ν (coupled ν m s p q D x y (velocity A y) - coupled ν m s p q E x y (velocity A y)) ≤
      2 * (B * (l/t)^(-N)) := by
  let e := p.embed h x
  let f := q.embed h y
  let S := setting ν m s p q D x y
  let U := setting ν m s p q E x y
  let Y := raw ν m s p q E x y (velocity A y)
  let H := fun P Q => Y (restrictMask e P) (restrictMask f Q)
  have hm : doubleIncrement H (p.origin D x) (q.origin D y) =
      doubleIncrement Y (p.origin E x) (q.origin E y) := by
    have ha := double_restrict e f Y (p.origin E x) (q.origin E y)
    simp only [e,f,p.embed_origin,q.embed_origin] at ha
    exact ha
  rw [coupled_center, coupled_center, ← hm,
    fluctuation_sub ν (double_support (raw_local ν m s p q D x y (velocity A y)) _ _)
      (double_support (fun P Q => raw_local ν m s p q E x y (velocity A y)
        (restrictMask e P) (restrictMask f Q)) _ _), two_mul]
  apply fluctuation_size
  apply double_difference_l2
  intro P Q
  let j := q.origin D y
  have hr (Q) : Restricts (S P Q) (U (restrictMask e P) (restrictMask f Q)) h :=
    setting_restrict m p q P Q h
  exact hs D E h y L l ht hl hw he (S P Q) (S P (insert j Q))
    (U (restrictMask e P) (restrictMask f Q)) (U (restrictMask e P) (restrictMask f (insert j Q)))
    (setting_valid m p q _ _ hd) (setting_valid m p q _ _ hd)
    (change_column m p q _ _) (hr _) (hr _)

end StressTensor.Affine.Exchange
end
