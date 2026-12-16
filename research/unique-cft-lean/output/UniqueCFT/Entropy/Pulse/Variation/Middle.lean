module

public import UniqueCFT.Entropy.Pulse.Variation.Shape
public import UniqueCFT.Geometry.Pulse.RailPiece
public import UniqueCFT.Geometry.Pulse.RailFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The open local segment in its initial disk frame

A signed profile determines only the two lateral arcs. The end
semicircles of a replacement depend on the marked endpoint alone.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Wedge PulseWord Set

def middlePiece (R h τ k : ℝ) (p : Path) (f : Shape) : RailPiece R where
  left := rim R false
  right := transport h τ k p ∘ rim R true
  edge i x := R - orient i (f i x)

variable {R h τ k : ℝ} {s : Speed R h τ k} {p q : Path} {f g : Shape}

theorem middle_endpoint (R h τ k : ℝ) (he : Path.endpoint p = Path.endpoint q) (f : Shape) :
    middlePiece R h τ k p f = middlePiece R h τ k q f := by
  rw [middlePiece,middlePiece,transport_eq_of_endpoint h τ k he]

theorem middle_regular (h τ k : ℝ) (p : Path) (hf : ∀ i, Layer.Lip (f i)) :
    (middlePiece R h τ k p f).Regular := by
  refine ⟨?_,?_,?_,fun _ => rfl,fun _ => rfl⟩
  · simp only [middlePiece]
    unfold rim
    fun_prop
  · simp only [middlePiece]
    unfold Function.comp transport move rim
    fun_prop
  · intro i
    exact continuous_const.sub ((continuous_orient i).comp (hf i).continuous)

theorem middle_span (R h τ k : ℝ) (p : Path) (f : Shape) (i : Bool) :
    (middlePiece R h τ k p f).span i = Icc 0 (offset R h τ k p i) := by
  cases i <;> simp [RailPiece.span,middlePiece,rim,move,transport,offset,mul_comm]

theorem middle_margin {z : ℝ × ℝ} :
    0 < (middlePiece R h τ k p f).margin z ↔
      |z.2| < R ∧ -width R z.2 < z.1 ∧
        z.1 < width R z.2 + duration h p + endBend h τ k p * z.2 := by
  rw [RailPiece.margin_pos]
  rfl

theorem middle_anti (h τ k : ℝ) (p : Path) (hfg : f ≤ g) :
    (middlePiece R h τ k p g).body ⊆ (middlePiece R h τ k p f).body := by
  intro x hx
  refine ⟨hx.1,fun z hz => ?_⟩
  rcases hz with hz | hz
  · exact hx.2 z (Or.inl hz)
  obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hz
  have he := hx.2 _ (Or.inr (mem_iUnion.mpr ⟨i,mem_image_of_mem
    ((middlePiece R h τ k p g).side i) hy⟩))
  have hu := abs_lt.mp (middle_margin.mp hx.1).1
  cases i
  · simp only [spacelike,RailPiece.side,middlePiece,orient_false] at he ⊢
    linarith only [he,mul_le_mul_of_nonneg_left (hfg false y) (sub_nonneg.mpr hu.1.le)]
  · simp only [spacelike,RailPiece.side,middlePiece,orient_true] at he ⊢
    linarith only [he,mul_le_mul_of_nonneg_left (hfg true y) (sub_nonneg.mpr hu.2.le)]

/-- The two arrows have the same horizontal advance but opposite
changes of the last null coordinate. -/
def ambient (R h τ k : ℝ) (l p : Path) (f : Shape) : RailPiece R where
  left := transport h τ k l ∘ rim R false
  right := transport h τ k (l++p) ∘ rim R true
  edge i x :=
    let y := x - offset R h τ k l i
    R - (orient i (f i y) + shear R h τ k l i y)

theorem ambient_regular (h τ k : ℝ) (l p : Path) (hf : ∀ i, Layer.Lip (f i)) :
    (ambient R h τ k l p f).Regular := by
  refine ⟨?_,?_,?_,fun _ => rfl,fun _ => rfl⟩
  · simp only [ambient]
    unfold Function.comp transport move rim
    fun_prop
  · simp only [ambient]
    unfold Function.comp transport move rim
    fun_prop
  · intro i
    have hl := (hf i).continuous
    simp only [ambient, shear]
    fun_prop

theorem ambient_margin {l : Path} {z : ℝ × ℝ} :
    0 < (ambient R h τ k l p f).margin z ↔ |z.2| < R ∧
      duration h l + endBend h τ k l * z.2 - width R z.2 < z.1 ∧
      z.1 < duration h (l++p) + endBend h τ k (l++p) * z.2 + width R z.2 := by
  rw [RailPiece.margin_pos]
  simp only [ambient,Function.comp_apply,transport,move,rim,orient_false,orient_true]
  constructor <;> rintro ⟨hu,hl,hr⟩ <;>
    exact ⟨hu,by linarith only [hl],by linarith only [hr]⟩

end UniqueCFT.Entropy.Pulse.Variation
end
