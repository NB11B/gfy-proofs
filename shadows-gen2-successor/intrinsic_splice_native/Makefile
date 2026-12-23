LLAMA_INC := $HOME/femto-mini/llama.cpp/include
GGML_INC  := $HOME/femto-mini/llama.cpp/ggml/include
LLAMA_LIB := $HOME/FemtoChat/app/llama
NVCC      := /opt/cuda/bin/nvcc

.PHONY: all run clean

all: dtbr_splice_bench

dtbr_splice_bench: dtbr_splice_bench.cu
	$(NVCC) -O3 -std=c++17 dtbr_splice_bench.cu \
		-I$(LLAMA_INC) -I$(GGML_INC) \
		-L$(LLAMA_LIB) -Xlinker -rpath,$(LLAMA_LIB) \
		-lllama -lggml -lggml-base -lggml-cuda -lggml-cpu -lcudart \
		-o dtbr_splice_bench

run: dtbr_splice_bench
	./dtbr_splice_bench

clean:
	rm -f dtbr_splice_bench
