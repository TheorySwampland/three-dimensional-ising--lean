module

public import UniqueCFT.Lattice.Strip.Window.Mixed.Checks
public import UniqueCFT.Lattice.Strip.Window.Mixed.Multiplier
public import UniqueCFT.Lattice.Strip.Window.Mixed.Near

/-! The two exterior approximations use the same sampled volume.
Resampling commutes with all window tests. Multiplication commutes
with every test preserving the two measured labels. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Mixed

open Entropy Filter MeasureTheory QFTModel.Ising3D
open Kosaki Mutual
open scoped Topology

set_option synthInstance.maxSize 1024

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ) {P : ℕ → Pair}
    (b : ∀ n, Buffer (P n)) (hV : Germ.Exhausts a (fun n => (b n).volume))
    {A L B R : ℕ → Finset PlaneSite} (ha : ∀ n, Disjoint (A n) (L n))
    (hb : ∀ n, Disjoint (B n) (R n)) (hS : ∀ n, A n ∪ L n = (P n).first)
    (hT : ∀ n, B n ∪ R n = (P n).second)

set_option maxHeartbeats 600000 in
theorem exterior {U W V Y : Set ℂ}
    (hA : Near a A U) (hB : Near a B V)
    (hL : Near a (fun n => (P n).first) W) (hR : Near a (fun n => (P n).second) Y) :
    ExteriorWordsOn (Germ.actual r b hV).compare (checks r W Y U V)
      (fun n X => readPair (split (ha n) (hS n)) (split (hb n) (hT n)) X = X) := by
  let M := Germ.actual r b hV
  rintro y ⟨u,v,h⟩
  rcases h with ⟨hu,hv,rfl⟩|⟨hu,hv,f,g,hf,hg,hfb,hgb,hy⟩
  · have he : ExteriorWords M.compare {Germ.localUpdate r u v} := by
      apply M.exterior_words
      rintro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact Germ.actual_update r u v (k := id) tendsto_id b hV
        (hL.fits r.limit.1 hV hu) (hR.fits r.limit.1 hV hv)
    obtain ⟨X,hx,hx',hc⟩ := he _ rfl
    exact ⟨X,hx,hx',hc.mono fun _ hn T _ => hn T⟩
  have he := label_multiply r b hV ha hb hS hT u v
    (hA.fits r.limit.1 hV hu) (hB.fits r.limit.1 hV hv) hf hg hfb hgb hy
  exact M.exterior_words_label (fun n => split (ha n) (hS n)) (fun n => split (hb n) (hT n))
    (W := {y}) (fun z hz => (Set.mem_singleton_iff.mp hz).symm ▸ he) y rfl

end UniqueCFT.StripWindow.Mixed
end
