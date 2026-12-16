module

public import UniqueCFT.Field.Spectrum.Realization
public import UniqueCFT.Field.Ordered.Definition

/-! Compact ordered real words as homogeneous OS vectors. Product
cutoffs take arbitrary joint tests into the positive-time submodule while
preserving products of real tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open OSReconstruction Filter
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open scoped Topology

variable {n : ℕ} (u : OrderedTest n)

def product : Test 2 n :=
  SchwartzMap.productTensor fun i => SchwartzMap.postcompCLM Complex.ofRealCLM (u.f i)

theorem product_apply (x : Config 2 n) : product u x = ((∏ i, u.f i (x i) : ℝ) : ℂ) := by
  rw [product, SchwartzMap.productTensor_apply, Complex.ofReal_prod]
  rfl

theorem product_support : HasCompactSupport (⇑(product u)) ∧
    tsupport (⇑(product u)) ⊆ OrderedPositiveTimeRegion 2 n := by
  let K := {x : Config 2 n | ∀ i, x i ∈ tsupport (⇑(u.f i))}
  have hK : IsCompact K := isCompact_pi_infinite fun i => (u.compact i).isCompact
  have hs : tsupport (⇑(product u)) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx i
    rw [Function.mem_support, product_apply, Complex.ofReal_ne_zero] at hx
    exact subset_closure (Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ i))
  refine ⟨hK.of_isClosed_subset (isClosed_tsupport _) hs, ?_⟩
  intro x hx i
  exact ⟨u.positive i _ (hs hx i),fun j hij => u.ordered i j hij _ (hs hx i) _ (hs hx j)⟩

def orderedSource : Source 2 n := ⟨product u,(product_support u).2,(product_support u).1⟩

def cut (g : Test 2 n) : euclideanPositiveTimeSubmodule (d := 2) n :=
  ⟨SchwartzMap.smulLeftCLM ℂ (product u) g, fun _ h =>
    (product_support u).2 ((SchwartzMap.tsupport_smulLeftCLM_subset _ _ h).2)⟩

def cutMap : Test 2 n →L[ℂ] euclideanPositiveTimeSubmodule (d := 2) n :=
  (SchwartzMap.smulLeftCLM ℂ (product u)).codRestrict _ fun g => (cut u g).2

theorem cut_apply (g : Test 2 n) (x : Config 2 n) :
    (cutMap u g).val x = product u x * g x :=
  SchwartzMap.smulLeftCLM_apply_apply (product u).hasTemperateGrowth _ _

def multiply (f : Fin n → RealTest) : OrderedTest n where
  f i := SchwartzMap.smulLeftCLM ℝ (u.f i) (f i)
  compact i := (u.compact i).isCompact.of_isClosed_subset (isClosed_tsupport _)
    ((SchwartzMap.tsupport_smulLeftCLM_subset _ _).trans Set.inter_subset_right)
  positive i p hp := u.positive i p ((SchwartzMap.tsupport_smulLeftCLM_subset _ _ hp).2)
  ordered i j hij p hp q hq := u.ordered i j hij p
    ((SchwartzMap.tsupport_smulLeftCLM_subset _ _ hp).2) q
    ((SchwartzMap.tsupport_smulLeftCLM_subset _ _ hq).2)

theorem cut_tensor (f : Fin n → RealTest) (g : Test 2 n)
    (hg : ∀ x, g x = ((∏ i, f i (x i) : ℝ) : ℂ)) :
    (cutMap u g).val = product (multiply u f) := by
  apply SchwartzMap.ext
  intro x
  rw [cut_apply, product_apply, hg, product_apply, ← Complex.ofReal_mul,
    ← Finset.prod_mul_distrib]
  apply congrArg Complex.ofReal
  apply Finset.prod_congr rfl
  intro i _
  exact (SchwartzMap.smulLeftCLM_apply_apply (u.f i).hasTemperateGrowth (f i) (x i)).symm

variable {E : Euclidean 2} {R : WightmanFamily 2}

def Pair.word (h : Pair E R) (u : OrderedTest n) : space R := h.ket (orderedSource u)

theorem Pair.realization_word (h : Pair E R) (u : OrderedTest n) :
    h.realization (h.word u) = source E (orderedSource u) := h.realization_ket _

end UniqueCFT.GNS.Spectrum.Wick
end
