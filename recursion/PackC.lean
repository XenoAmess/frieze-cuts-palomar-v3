module
public import Engine
@[expose] public section
open Sorting Recursion Registers
namespace PackC
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
def slice40 : List Code := [(7,112211212112111111112),(7,112212122212221111111)]
private theorem test40 : slice40.all (check address value) := by decide +kernel
def slice41 : List Code := [(7,112212212212111111111)]
private theorem test41 : slice41.all (check address value) := by decide +kernel
def slice42 : List Code := [(7,112212212212121211111)]
private theorem test42 : slice42.all (check address value) := by decide +kernel
def slice43 : List Code := [(7,112212212212211121111)]
private theorem test43 : slice43.all (check address value) := by decide +kernel
def slice44 : List Code := [(7,112212221212211111111),(7,112212222111121111111)]
private theorem test44 : slice44.all (check address value) := by decide +kernel
def slice45 : List Code := [(7,112221111222211111111),(7,112221211111111111111)]
private theorem test45 : slice45.all (check address value) := by decide +kernel
def slice46 : List Code := [(7,112221211121121211111),(7,112221211211211112111)]
private theorem test46 : slice46.all (check address value) := by decide +kernel
def slice47 : List Code := [(7,112221211222211111111),(7,112221212112111111111)]
private theorem test47 : slice47.all (check address value) := by decide +kernel
def slice48 : List Code := [(7,112221212212111111111),(7,112221212212121211111)]
private theorem test48 : slice48.all (check address value) := by decide +kernel
def slice49 : List Code := [(7,112221221212211111111),(7,112221222112211111111)]
private theorem test49 : slice49.all (check address value) := by decide +kernel
def slice50 : List Code := [(7,112221222112211111112),(7,112222111222211111111),(7,112222112222122211111),(7,112222122122221111111),(7,112222211111111111111),(7,112222211121121211111),(7,112222211221212221111),(7,112222211222211111111),(7,112222211222211112211),(7,112222211222211211111),(7,112222211222211211112),(7,112222212112111111111),(7,112222212122121211111),(7,112222212122211121111),(7,112222212212111111111),(7,112222212212121211111),(7,112222212222111111111),(7,112222212222121211111),(7,112222212222122211111)]
private theorem test50 : slice50.all (check address value) := by decide +kernel
def slice51 : List Code := [(7,112222212222212221111),(7,112222221212211111111),(7,112222221222211111111),(7,112222221222221211111),(7,112222222112211111111),(7,112222222112211111112),(7,112222222122221111111),(7,112222222122221112211),(7,112222222211122211111),(7,112222222211221112111),(7,112222222212211111111),(7,121112211211111211111)]
private theorem test51 : slice51.all (check address value) := by decide +kernel
def slice52 : List Code := [(7,121122212212111211111),(7,121122222111111111111)]
private theorem test52 : slice52.all (check address value) := by decide +kernel
def slice53 : List Code := [(7,121122222111121211111)]
private theorem test53 : slice53.all (check address value) := by decide +kernel
def slice54 : List Code := [(7,121122222111211121111),(7,121122222112111111111)]
private theorem test54 : slice54.all (check address value) := by decide +kernel
def slice55 : List Code := [(7,121211221111111111111),(7,121221212212111112111)]
private theorem test55 : slice55.all (check address value) := by decide +kernel
def slice56 : List Code := [(7,121221221111111111111),(7,121221221211112211111)]
private theorem test56 : slice56.all (check address value) := by decide +kernel
def slice57 : List Code := [(7,121221221211211112111),(7,121221222112111111111),(7,121222121222211111111),(7,121222211222111211111)]
private theorem test57 : slice57.all (check address value) := by decide +kernel
def slice58 : List Code := [(7,121222221111111111111),(7,121222221121121211111),(7,121222221122111111211),(7,121222221221212221111),(7,121222221222211111111),(7,121222221222211112211),(7,121222221222211211111),(7,121222221222211211112),(7,121222222112111111111),(7,121222222122121211111),(7,121222222122211121111),(7,121222222212111111111),(7,121222222212121211111),(7,122111221111111111111),(7,122111221111111111211)]
private theorem test58 : slice58.all (check address value) := by decide +kernel
def slice59 : List Code := [(7,122112112212111111111),(7,122112121211211111111)]
private theorem test59 : slice59.all (check address value) := by decide +kernel
def slice60 : List Code := [(7,122112221111111111211),(7,122112221121121211211)]
private theorem test60 : slice60.all (check address value) := by decide +kernel
def certified : {l : List Code // l.all (check address value)} :=
  ⟨[slice40,slice41,slice42,slice43,slice44,slice45,slice46,slice47,slice48,slice49,slice50,slice51,slice52,slice53,slice54,slice55,slice56,slice57,slice58,slice59,slice60].flatten,by
    simp only [List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,Bool.and_true,
      test40,test41,test42,test43,test44,test45,test46,test47,test48,test49,test50,test51,test52,test53,test54,test55,test56,test57,test58,test59,test60]⟩
end PackC
