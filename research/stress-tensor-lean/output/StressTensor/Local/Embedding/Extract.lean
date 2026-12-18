module

public import StressTensor.Local.Embedding.Moving
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-! Compactness of translated finite partitions. Along one subsequence
the label, the full predecessor mask and the rescaled offset stabilize.
No cardinality or ordering condition is imposed on the chosen masks. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Embedding

open Filter QFTInfra.Foundation QFTModel.Ising3D
open StressTensor.Contact (physicalBox coarseSide coarseSide_pos)
open scoped Topology

variable {s : ℕ → ℕ} {D : ℕ → Finset Site} {M : ℕ} {a : ℕ → ℝ} {h : ℝ}

theorem extract (hp : ∀ n, 0 < s n) (hD : ∀ᶠ n in atTop, D n ⊆ Grid.Box (s n) M)
    (o : ∀ n, Affine.Offset (s n)) (j : ∀ n, Affine.Label (D n) (s n) (o n).val)
    (S : ∀ n, Finset (Affine.Label (D n) (s n) (o n).val)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (y : Point 2) (j' : Site) (S' : Finset Site),
      ‖y‖ ≤ 1 ∧ Tendsto (fun n => latticePoint (Grid.mesh (s (φ n))) (o (φ n)).val) atTop (𝓝 y) ∧
      (∀ n, D (φ n) ⊆ Grid.Box (s (φ n)) M) ∧
      (∀ n, (j (φ n)).val = j') ∧ (∀ n, (S (φ n)).image Subtype.val = S') := by
  let K := box (M+1)
  have he : ∃ᶠ n in atTop, ∃ p ∈ K ×ˢ K.powerset,
      D n ⊆ Grid.Box (s n) M ∧ (j n).val = p.1 ∧ (S n).image Subtype.val = p.2 := by
    refine (hD.mono fun n hn => ?_).frequently
    have hh := label_bound (hp n) hn (o n)
    refine ⟨((j n).val, (S n).image Subtype.val),
      Finset.mem_product.mpr ⟨hh (j n).property, Finset.mem_powerset.mpr ?_⟩,hn,rfl,rfl⟩
    intro i hi
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi
    exact hh u.property
  obtain ⟨p,_,hu⟩ := (frequently_exists_finset _).mp he
  obtain ⟨ψ,hψ,hp'⟩ := extraction_of_frequently_atTop hu
  have ho (n : ℕ) : latticePoint (Grid.mesh (s (ψ n))) (o (ψ n)).val ∈
      Metric.closedBall (0 : Point 2) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact offset_norm (hp _) _
  obtain ⟨y,hy,τ,hτ,ht⟩ := (isCompact_closedBall (0 : Point 2) 1).tendsto_subseq ho
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  exact ⟨ψ ∘ τ,hψ.comp hτ,y,p.1,p.2,hy,ht,fun n => (hp' (τ n)).1,
    fun n => (hp' (τ n)).2.1,fun n => (hp' (τ n)).2.2⟩

theorem center_position {s : ℕ} (hs : 0 < s) (a : ℝ) (o j : Site) :
    latticePoint a (o + s • j) =
      (a*s) • (latticePoint (Grid.mesh s) o + latticePoint 1 j) := by
  rw [smul_add, ← rescale hs]
  ext i
  simp [latticePoint, nsmul_eq_mul, mul_add, mul_assoc]

theorem center_limit {o : ℕ → Site} {y : Point 2} (hp : ∀ n, 0 < s n)
    (ht : Tendsto (fun n => a n * (s n:ℝ)) atTop (𝓝 h))
    (ho : Tendsto (fun n => latticePoint (Grid.mesh (s n)) (o n)) atTop (𝓝 y))
    (j : ∀ n, Affine.Label (D n) (s n) (o n)) {k : Site} (hj : ∀ n, (j n).val = k) :
    Tendsto (fun n => latticePoint (a n) (Affine.center (D n) (s n) (o n) (j n))) atTop
      (𝓝 (h • (y + latticePoint 1 k))) := by
  refine (ht.smul (ho.add_const (latticePoint 1 k))).congr fun n => ?_
  rw [Affine.center, center_position (hp n), hj]

end StressTensor.Local.Embedding
end
