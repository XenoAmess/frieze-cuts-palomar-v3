module
public import Engine
@[expose] public section
open Sorting Recursion Registers
namespace PackB
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
def slice20 : List Code := [(7,111222121222221211111)]
private theorem test20 : slice20.all (check address value) := by decide +kernel
def slice21 : List Code := [(7,111222122212221112111)]
private theorem test21 : slice21.all (check address value) := by decide +kernel
def slice22 : List Code := [(7,111222221111111111111),(7,111222221112111111111)]
private theorem test22 : slice22.all (check address value) := by decide +kernel
def slice23 : List Code := [(7,111222221112111111211)]
private theorem test23 : slice23.all (check address value) := by decide +kernel
def slice24 : List Code := [(7,111222221121121211111)]
private theorem test24 : slice24.all (check address value) := by decide +kernel
def slice25 : List Code := [(7,111222221122111111211)]
private theorem test25 : slice25.all (check address value) := by decide +kernel
def slice26 : List Code := [(7,111222221122121211111)]
private theorem test26 : slice26.all (check address value) := by decide +kernel
def slice27 : List Code := [(7,111222221122121211211)]
private theorem test27 : slice27.all (check address value) := by decide +kernel
def slice28 : List Code := [(7,111222221212121211121)]
private theorem test28 : slice28.all (check address value) := by decide +kernel
def slice29 : List Code := [(7,111222221212211111111)]
private theorem test29 : slice29.all (check address value) := by decide +kernel
def slice30 : List Code := [(7,111222221212211211111)]
private theorem test30 : slice30.all (check address value) := by decide +kernel
def slice31 : List Code := [(7,111222222112111111111),(7,112111211111111111111)]
private theorem test31 : slice31.all (check address value) := by decide +kernel
def slice32 : List Code := [(7,112121212112111111111),(7,112122122122221111111)]
private theorem test32 : slice32.all (check address value) := by decide +kernel
def slice33 : List Code := [(7,112122211222211211111)]
private theorem test33 : slice33.all (check address value) := by decide +kernel
def slice34 : List Code := [(7,112122212112111111111),(7,112122212122121211111)]
private theorem test34 : slice34.all (check address value) := by decide +kernel
def slice35 : List Code := [(7,112122212122211121111)]
private theorem test35 : slice35.all (check address value) := by decide +kernel
def slice36 : List Code := [(7,112122221122211111211)]
private theorem test36 : slice36.all (check address value) := by decide +kernel
def slice37 : List Code := [(7,112122222112211111111)]
private theorem test37 : slice37.all (check address value) := by decide +kernel
def slice38 : List Code := [(7,112122222112211111112)]
private theorem test38 : slice38.all (check address value) := by decide +kernel
def slice39 : List Code := [(7,112211211111111111111),(7,112211212112111111111)]
private theorem test39 : slice39.all (check address value) := by decide +kernel
def certified : {l : List Code // l.all (check address value)} :=
  ⟨[slice20,slice21,slice22,slice23,slice24,slice25,slice26,slice27,slice28,slice29,slice30,slice31,slice32,slice33,slice34,slice35,slice36,slice37,slice38,slice39].flatten,by
    simp only [List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,Bool.and_true,
      test20,test21,test22,test23,test24,test25,test26,test27,test28,test29,test30,test31,test32,test33,test34,test35,test36,test37,test38,test39]⟩
end PackB
