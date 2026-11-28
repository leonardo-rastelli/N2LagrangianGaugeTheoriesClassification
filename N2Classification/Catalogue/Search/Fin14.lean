import N2Classification.Catalogue.Search.Root14_dom
import N2Classification.Catalogue.Search.Root14_5_0
import N2Classification.Catalogue.Search.Root14_5_1
import N2Classification.Catalogue.Search.Root14_5_2
import N2Classification.Catalogue.Search.Root14_5_3
import N2Classification.Catalogue.Search.Root14_6_0
import N2Classification.Catalogue.Search.Root14_6_1
import N2Classification.Catalogue.Search.Root14_6_2
import N2Classification.Catalogue.Search.Root14_6_3
import N2Classification.Catalogue.Search.Root14_6_4
import N2Classification.Catalogue.Search.Root14_6_5
import N2Classification.Catalogue.Search.Root14_6_6
import N2Classification.Catalogue.Search.Root14_6_7
import N2Classification.Catalogue.Search.Root14_6_8
import N2Classification.Catalogue.Search.Root14_6_9
import N2Classification.Catalogue.Search.Root14_6_10
import N2Classification.Catalogue.Search.Root14_6_11
import N2Classification.Catalogue.Search.Root14_6_12
import N2Classification.Catalogue.Search.Root14_6_13
import N2Classification.Catalogue.Search.Root14_6_14
import N2Classification.Catalogue.Search.Root14_6_15
import N2Classification.Catalogue.Search.Root14_6_16
import N2Classification.Catalogue.Search.Root14_6_17
import N2Classification.Catalogue.Search.Root14_6_18
import N2Classification.Catalogue.Search.Root14_6_19
import N2Classification.Catalogue.Search.Root14_6_20
import N2Classification.Catalogue.Search.Root14_6_21
import N2Classification.Catalogue.Search.Root14_6_22
import N2Classification.Catalogue.Search.Root14_6_23
import N2Classification.Catalogue.Search.Root14_6_24
import N2Classification.Catalogue.Search.Root14_6_25
import N2Classification.Catalogue.Search.Root14_6_26
import N2Classification.Catalogue.Search.Root14_6_27
import N2Classification.Catalogue.Search.Root14_6_28
import N2Classification.Catalogue.Search.Root14_6_29
import N2Classification.Catalogue.Search.Root14_6_30
import N2Classification.Catalogue.Search.Root14_6_31
import N2Classification.Catalogue.Search.Root14_6_32
import N2Classification.Catalogue.Search.Root14_6_33
import N2Classification.Catalogue.Search.Root14_6_34
import N2Classification.Catalogue.Search.Root14_6_35
import N2Classification.Catalogue.Search.Root14_6_36
import N2Classification.Catalogue.Search.Root14_6_37
import N2Classification.Catalogue.Search.Root14_6_38
import N2Classification.Catalogue.Search.Root14_6_39
import N2Classification.Catalogue.Search.Root14_6_40
import N2Classification.Catalogue.Search.Root14_6_41
import N2Classification.Catalogue.Search.Root14_6_42
import N2Classification.Catalogue.Search.Root14_6_43
import N2Classification.Catalogue.Search.Root14_6_44
import N2Classification.Catalogue.Search.Root14_6_45
import N2Classification.Catalogue.Search.Root14_6_46
import N2Classification.Catalogue.Search.Root14_6_47
import N2Classification.Catalogue.Search.Root14_6_48
import N2Classification.Catalogue.Search.Root14_6_49
import N2Classification.Catalogue.Search.Root14_6_50
import N2Classification.Catalogue.Search.Root14_6_51
import N2Classification.Catalogue.Search.Root14_9_0
import N2Classification.Catalogue.Search.Root14_10_0
import N2Classification.Catalogue.Search.Root14_10_1
import N2Classification.Catalogue.Search.Root14_10_2
import N2Classification.Catalogue.Search.Root14_10_3
import N2Classification.Catalogue.Search.Root14_10_4
import N2Classification.Catalogue.Search.Root14_10_5
import N2Classification.Catalogue.Search.Root14_10_6
import N2Classification.Catalogue.Search.Root14_10_7
import N2Classification.Catalogue.Search.Root14_14_0
import N2Classification.Catalogue.Search.Root14_14_1
import N2Classification.Catalogue.Search.Root14_14_2
import N2Classification.Catalogue.Search.Root14_14_3
import N2Classification.Catalogue.Search.Root14_14_4
import N2Classification.Catalogue.Search.Root14_14_5

/-!
# `P6FinAt M` for `M ≤ 14` (kernel, memoised)

From the memo table `tab14` (647 states; `Chk14.lean`) and the root checks: every rooted tree of
the search model with root label `M ≤ 14` is ADE (`adeT`) or, up to the order of children, a tree
recognised by `goodB` (sporadic skeleton or degenerate trunk `trunk ea eb 0`). The non-ADE trees
(materialised by `matS`) number 70, 259, 18, 72, 41 at `M = 5, 6, 9, 10, 14` (with repetitions
up to automorphism), none at the other `M ≤ 14`.
-/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bad14_5 : (badAt tab14 5).all goodB = true := by
  have := all_of_ranges goodB (badAt tab14 5) 20 4 0 (fun j hj => by
    match j, hj with
      | 0, _ => exact bad14_5_0
      | 1, _ => exact bad14_5_1
      | 2, _ => exact bad14_5_2
      | 3, _ => exact bad14_5_3
      | _ + 4, h => exact absurd h (by omega)) (by decide +kernel)
  simpa using this

set_option maxRecDepth 100000 in
theorem bad14_6 : (badAt tab14 6).all goodB = true := by
  have := all_of_ranges goodB (badAt tab14 6) 5 52 0 (fun j hj => by
    match j, hj with
      | 0, _ => exact bad14_6_0
      | 1, _ => exact bad14_6_1
      | 2, _ => exact bad14_6_2
      | 3, _ => exact bad14_6_3
      | 4, _ => exact bad14_6_4
      | 5, _ => exact bad14_6_5
      | 6, _ => exact bad14_6_6
      | 7, _ => exact bad14_6_7
      | 8, _ => exact bad14_6_8
      | 9, _ => exact bad14_6_9
      | 10, _ => exact bad14_6_10
      | 11, _ => exact bad14_6_11
      | 12, _ => exact bad14_6_12
      | 13, _ => exact bad14_6_13
      | 14, _ => exact bad14_6_14
      | 15, _ => exact bad14_6_15
      | 16, _ => exact bad14_6_16
      | 17, _ => exact bad14_6_17
      | 18, _ => exact bad14_6_18
      | 19, _ => exact bad14_6_19
      | 20, _ => exact bad14_6_20
      | 21, _ => exact bad14_6_21
      | 22, _ => exact bad14_6_22
      | 23, _ => exact bad14_6_23
      | 24, _ => exact bad14_6_24
      | 25, _ => exact bad14_6_25
      | 26, _ => exact bad14_6_26
      | 27, _ => exact bad14_6_27
      | 28, _ => exact bad14_6_28
      | 29, _ => exact bad14_6_29
      | 30, _ => exact bad14_6_30
      | 31, _ => exact bad14_6_31
      | 32, _ => exact bad14_6_32
      | 33, _ => exact bad14_6_33
      | 34, _ => exact bad14_6_34
      | 35, _ => exact bad14_6_35
      | 36, _ => exact bad14_6_36
      | 37, _ => exact bad14_6_37
      | 38, _ => exact bad14_6_38
      | 39, _ => exact bad14_6_39
      | 40, _ => exact bad14_6_40
      | 41, _ => exact bad14_6_41
      | 42, _ => exact bad14_6_42
      | 43, _ => exact bad14_6_43
      | 44, _ => exact bad14_6_44
      | 45, _ => exact bad14_6_45
      | 46, _ => exact bad14_6_46
      | 47, _ => exact bad14_6_47
      | 48, _ => exact bad14_6_48
      | 49, _ => exact bad14_6_49
      | 50, _ => exact bad14_6_50
      | 51, _ => exact bad14_6_51
      | _ + 52, h => exact absurd h (by omega)) (by decide +kernel)
  simpa using this

set_option maxRecDepth 100000 in
theorem bad14_9 : (badAt tab14 9).all goodB = true := by
  have := all_of_ranges goodB (badAt tab14 9) 20 1 0 (fun j hj => by
    match j, hj with
      | 0, _ => exact bad14_9_0
      | _ + 1, h => exact absurd h (by omega)) (by decide +kernel)
  simpa using this

set_option maxRecDepth 100000 in
theorem bad14_10 : (badAt tab14 10).all goodB = true := by
  have := all_of_ranges goodB (badAt tab14 10) 10 8 0 (fun j hj => by
    match j, hj with
      | 0, _ => exact bad14_10_0
      | 1, _ => exact bad14_10_1
      | 2, _ => exact bad14_10_2
      | 3, _ => exact bad14_10_3
      | 4, _ => exact bad14_10_4
      | 5, _ => exact bad14_10_5
      | 6, _ => exact bad14_10_6
      | 7, _ => exact bad14_10_7
      | _ + 8, h => exact absurd h (by omega)) (by decide +kernel)
  simpa using this

set_option maxRecDepth 100000 in
theorem bad14_14 : (badAt tab14 14).all goodB = true := by
  have := all_of_ranges goodB (badAt tab14 14) 7 6 0 (fun j hj => by
    match j, hj with
      | 0, _ => exact bad14_14_0
      | 1, _ => exact bad14_14_1
      | 2, _ => exact bad14_14_2
      | 3, _ => exact bad14_14_3
      | 4, _ => exact bad14_14_4
      | 5, _ => exact bad14_14_5
      | _ + 6, h => exact absurd h (by omega)) (by decide +kernel)
  simpa using this

theorem finAt_le14 : ∀ M, M ≤ 14 → P6FinAt M := by
  intro M hM
  have h : rootChk tab14 M = true := by
    match M, hM with
    | 0, _ => exact rootChk_of dom14_0 bad14_0
    | 1, _ => exact rootChk_of dom14_1 bad14_1
    | 2, _ => exact rootChk_of dom14_2 bad14_2
    | 3, _ => exact rootChk_of dom14_3 bad14_3
    | 4, _ => exact rootChk_of dom14_4 bad14_4
    | 5, _ => exact rootChk_of dom14_5 bad14_5
    | 6, _ => exact rootChk_of dom14_6 bad14_6
    | 7, _ => exact rootChk_of dom14_7 bad14_7
    | 8, _ => exact rootChk_of dom14_8 bad14_8
    | 9, _ => exact rootChk_of dom14_9 bad14_9
    | 10, _ => exact rootChk_of dom14_10 bad14_10
    | 11, _ => exact rootChk_of dom14_11 bad14_11
    | 12, _ => exact rootChk_of dom14_12 bad14_12
    | 13, _ => exact rootChk_of dom14_13 bad14_13
    | 14, _ => exact rootChk_of dom14_14 bad14_14
  exact finAt_of_memo tab14_memo h

end N2.Catalogue.Search
