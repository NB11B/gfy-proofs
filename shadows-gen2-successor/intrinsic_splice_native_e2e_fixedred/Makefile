LLAMA_INC := $HOME/femto-mini/llama.cpp/include
GGML_INC  := $HOME/femto-mini/llama.cpp/ggml/include
LLAMA_LIB := $HOME/FemtoChat/app/llama
NVCC      := /opt/cuda/bin/nvcc

.PHONY: all run clean

all: dtbr_splice_e2e_fixedred

dtbr_splice_e2e_fixedred: dtbr_splice_e2e_fixedred.cu
	$(NVCC) -O3 -std=c++17 -arch=sm_120 dtbr_splice_e2e_fixedred.cu \
		-I$(LLAMA_INC) -I$(GGML_INC) \
		-L$(LLAMA_LIB) -Xlinker -rpath,$(LLAMA_LIB) \
		-lllama -lggml -lggml-base -lcudart \
		-o dtbr_splice_e2e_fixedred

run: dtbr_splice_e2e_fixedred
	./dtbr_splice_e2e_fixedred

clean:
	rm -f dtbr_splice_e2e_fixedred
