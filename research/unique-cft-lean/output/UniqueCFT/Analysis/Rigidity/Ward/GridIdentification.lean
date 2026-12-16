module

public import UniqueCFT.Analysis.Rigidity.Ward.GridLinear
public import UniqueCFT.Analysis.Rigidity.Ward.OffsetValue
public import UniqueCFT.Analysis.Rigidity.Ward.Approximation
import Mathlib.Tactic.Abel

/-! Split a differentiated lattice row into its exterior and one
interior for each mark. Different real coordinates may require
different choices of the growing radius and spectral cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile (Grid Config separation site)
open Filter
open scoped Topology

variable {ι E F W : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {χ : Position → ℝ} {r : ℝ} {p Q : E →L[ℝ] F} {J : ℝ → F →L[ℝ] F}
    {G : Kernel ι F W} {K : Kernel (Option ι) F W} {w : F}
    {x : Config ι} {v : ι → E} {b : ℕ}

theorem approximation_eq (hg : Slots G x) (hr : 0 < r) (n : ℕ) :
    approximation χ r p Q J G K w n x v =
      regulated χ (r^n) K w x (p ∘ v) +
        ∑ i, G x (insert p (Q + (J (logRadius r n)).comp p) v i) := by
  have he (i : ι) :
      G x (insert p (Q + (J (logRadius r n)).comp p) v i) =
        G x (insert p Q v i) + G x (insert 1 (J (logRadius r n)) (p ∘ v) i) :=
    hg.add (p ∘ v) i (Q (v i)) (J (logRadius r n) (p (v i)))
  have hi : (1 : F →L[ℝ] F) ∘ (p ∘ v) = p ∘ v := rfl
  simp only [he,Finset.sum_add_distrib,approximation,response,corrected,exp_logRadius hr,hi]
  abel

def Split (χ : Position → ℝ) (r : ℝ) (p Q : E →L[ℝ] F) (J : ℝ → F →L[ℝ] F)
    (G : Kernel ι F W) (K : Kernel (Option ι) F W) (w : F)
    (x : Config ι) (v : ι → E) (l : W →ₗ[ℝ] ℝ) (a : ℝ) : Prop :=
  ∃ (d : ℕ) (inner : ι → Offset ℝ) (outer : Offset ℝ), 0 < d ∧
    (∀ s, Discard (fun k i j => inner s k i j - l (G x
      (insert p (Q + (J (logRadius r (gapLevel d k+j))).comp p) v s)))) ∧
    Discard (fun k j i => outer k i j - l (regulated χ (r^(gapLevel d k+j)) K w x (p ∘ v))) ∧
    ∀ i j, Tendsto (fun k => outer k i j + ∑ s, inner s k i j) atTop (𝓝 a)

theorem Split.value {l : W →ₗ[ℝ] ℝ} {a y : ℝ} {L : List ℝ}
    (h : Split χ r p Q J G K w x v l a) (hg : Slots G x) (hr : 0 < r) (hL : 1 ∉ L)
    (hu : Tendsto (average L (fun n => l (approximation χ r p Q J G K w n x v))) atTop (𝓝 y)) :
    a = y := by
  obtain ⟨d,inner,outer,hd,hi,ho,ht⟩ := h
  let I (n : ℕ) := ∑ s, l (G x (insert p (Q + (J (logRadius r n)).comp p) v s))
  let O (n : ℕ) := l (regulated χ (r^n) K w x (p ∘ v))
  have hin : Discard (fun k i j => (∑ s, inner s k i j) - I (gapLevel d k+j)) := by
    have hsum := Discard.sum (s := Finset.univ)
      (U := fun s k i j => inner s k i j - l (G x
        (insert p (Q + (J (logRadius r (gapLevel d k+j))).comp p) v s))) (fun i _ => hi i)
    convert hsum using 1
    ext k i j
    simp only [I,Finset.sum_apply,Finset.sum_sub_distrib]
  refine split_value (inner := fun k i j => ∑ s, inner s k i j) (outer := outer)
    (I := I) (O := O) hin ho (gapLevel_grows hd) hL ?_ ht
  have he : (fun n => l (approximation χ r p Q J G K w n x v)) = fun n => O n + I n := by
    funext n
    rw [approximation_eq hg hr,map_add,map_sum]
  rwa [he] at hu

variable [Nontrivial ι] [FiniteDimensional ℝ W]

theorem grid_identification {f : Config ι → W}
    (hg : ∀ y ∈ (separation ι).region, Slots G y) (hr : 0 < r)
    (h : ∀ (n : ℕ) (z : Grid (ι × Fin 3)), site b n z ∈ (separation ι).region →
      ∀ l : W →ₗ[ℝ] ℝ, Split χ r p Q J G K w (site b n z) v l (l (f (site b n z)))) :
    GridValue b (separation ι).region (fun y n => approximation χ r p Q J G K w n y v) f := by
  refine GridValue.coordinates fun l n z hz L hL y hu => ?_
  exact (h n z hz l).value (hg _ hz) hr hL hu

end UniqueCFT.Rigidity.Ward
end
