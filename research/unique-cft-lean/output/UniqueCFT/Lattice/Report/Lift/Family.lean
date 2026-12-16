module

public import UniqueCFT.Lattice.Report.Lift.Weighted

/-! The two pointings of the likelihood product are chosen separately.
A single subsequence realizes an arbitrary finite family of local
kernels and all of their pairings on the original critical lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open MeasureTheory Filter QFTModel.Ising3D
open scoped Topology Classical BoundedContinuousFunction

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {i : P.menu.I}
    {μ : FieldLaw} {s : ℕ → ℕ} {A : Type} [Fintype A]

abbrev Window (A : Type) := Σ S : Finset Site, (↥S → A)

namespace Window

def mark (a : A) (D : Window A) (z : Site) :=
  if h : z ∈ D.1 then D.2 ⟨z,h⟩ else a

def encode (S : Finset Site) (x : Site → A) : Window A := ⟨S,fun i => x i⟩

omit [Fintype A] in
theorem sites (S : Finset Site) (x : Site → A) : (encode S x).1 = S := rfl

theorem encode_record (a : A) (K : Kernel A) (S : Finset Site) (x : Site → A) (X : TemperedField) :
    record K S (mark a (encode S x)) X = record K S x X := by
  refine Finset.prod_congr rfl fun z hz => ?_
  simp [mark,encode,hz]

end Window

variable {I : Type} [Fintype I] [Nonempty I] {K : I → Kernel P.menu.A}

theorem Width.family (w : Width ν p μ s) (hi : ∀ᶠ j in atTop, P.applicable (s j) i)
    (hK : ∀ b, Eligible P i μ (K b)) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ W : I → ∀ j, Allowed P (s (t j)),
      (∀ b j, (W b j).slot = i) ∧ ∀ b c, Paired (s ∘ t) (W b) (W c) μ (K b) (K c) := by
  let F := fun b => Classical.choice ((hK b).series w)
  obtain ⟨b₀⟩ := ‹Nonempty I›
  obtain ⟨a⟩ := (K b₀ 0).nonempty
  let J := I × Window P.menu.A
  let g := fun (u : J) j => record ((F u.1).sensor j).read u.2.1 (Window.mark a u.2)
  let f := fun (u : J) => record (K u.1) u.2.1 (Window.mark a u.2)
  have hc (u : J) (j : ℕ) : Continuous (g u j) := sensor_record _ _ _
  have ht (u : J) : ∀ᵐ X ∂μ.toMeasure, Tendsto (fun j => g u j X) atTop (𝓝 (f u X)) :=
    (F u.1).record w _ _
  let G := fun (z : J × J) j X => g z.1 j X * g z.2 j X
  let H := fun (z : J × J) X => f z.1 X * f z.2 X
  have hG (z : J × J) (j : ℕ) : Continuous (G z j) := (hc _ _).mul (hc _ _)
  have hb (z : J × J) (j : ℕ) (X : TemperedField) : |G z j X| ≤ 1 := by
    simp only [G,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (record_bound _ _ _ _)).trans
      (record_bound _ _ _ _)
  have he (z : J × J) (X : TemperedField) : |H z X| ≤ 1 := by
    simp only [H,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (record_bound _ _ _ _)).trans
      (record_bound _ _ _ _)
  have hT (z : J × J) : ∀ᵐ X ∂μ.toMeasure, Tendsto (fun j => G z j X) atTop (𝓝 (H z X)) := by
    filter_upwards [ht z.1,ht z.2] with X h₁ h₂
    exact h₁.mul h₂
  let _ : Nonempty J := ⟨⟨b₀,Window.encode ∅ (fun _ => a)⟩⟩
  have hq (j : ℕ) : ∀ᶠ k in atTop, ∀ b, ∃ Y : Allowed P (s k), Y.slot = i ∧
      Matches Y ((F b).sensor j).read :=
    eventually_all.mpr fun b => (F b).realize w hi j
  obtain ⟨t,hm,hW,hd⟩ := w.diagonal hG hb hT hq
  choose V hV hv using hW
  refine ⟨t,hm,fun b j => V j b,fun b j => hV j b,?_⟩
  intro b c S T x y R
  let z : J × J := ((b,Window.encode S x),(c,Window.encode T y))
  have hl := (w.comp hm.tendsto_atTop).weighted (hc := hG z) (hb z) (he z) (hT z) (hd z) R
  have hu (b : I) (j : ℕ) (S : Finset Site) (x : Site → P.menu.A) (σ : SpinConfiguration) :=
    (hv j b).record σ S x
  simpa only [z,G,g,H,f,Window.sites,Window.encode_record,lattice,mul_assoc,
    Function.comp_apply,hu] using hl

theorem Width.paired (w : Width ν p μ s) (hi : ∀ᶠ j in atTop, P.applicable (s j) i)
    {K H : Kernel P.menu.A} (hK : Eligible P i μ K) (hH : Eligible P i μ H) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ W V : ∀ j, Allowed P (s (t j)),
      Paired (s ∘ t) W W μ K K ∧ Paired (s ∘ t) V V μ H H ∧ Paired (s ∘ t) W V μ K H := by
  let L : Bool → Kernel P.menu.A := fun b => if b then K else H
  have hL : ∀ b, Eligible P i μ (L b) := by
    intro b
    cases b
    · exact hH
    exact hK
  obtain ⟨t,ht,W,_,h⟩ := w.family hi hL
  exact ⟨t,ht,W true,W false,h true true,h false false,h true false⟩

theorem Eligible.realized {K : Kernel P.menu.A} (h : Eligible P i μ K)
    (w : Width ν p μ s) (hi : ∀ᶠ j in atTop, P.applicable (s j) i) : Realized P μ K := by
  obtain ⟨t,ht,W,_,hW,_,_⟩ := w.paired hi h h
  have hu := w.comp ht.tendsto_atTop
  exact ⟨s ∘ t,W,hu.late,hu.field,hW.mixed⟩

end UniqueCFT.Report.Lift
end
